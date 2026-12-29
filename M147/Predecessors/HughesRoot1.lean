module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 RootFoundationProof
section
/-! Local proof of `Engine.DefsPins` (not for the gate until the audit passes). -/

namespace EnginePinsProof

open Reg Count Dirty Matrix Engine

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  unfold dZ
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-(round x) : ℤ) : ℝ)| := round_le (-x) (-(round x))
      _ = |x - round x| := by
        push_cast
        rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · calc |x - round x| ≤ |x - ((-(round (-x)) : ℤ) : ℝ)| := round_le x (-(round (-x)))
      _ = |-x - round (-x)| := by
        push_cast
        rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

theorem dZ_add_int (x : ℝ) (n : ℤ) : dZ (x + n) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem key (θ : ℝ) (m : ℤ) (L A0 Y : ℝ) :
    (∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
      dZ ((-θ + m) - h / kk) ≤ 2 * L ^ A0 / Y) ↔
    (∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
      dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y) := by
  have hd : ∀ (h : ℤ) (kk : ℕ), dZ ((-θ + m) - h / kk) = dZ (θ - ((-h : ℤ) : ℝ) / kk) := by
    intro h kk
    rw [show (-θ + m) - (h : ℝ) / kk = -(θ - ((-h : ℤ) : ℝ) / kk) + (m : ℝ) by push_cast; ring]
    rw [dZ_add_int, dZ_neg]
  constructor
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, by rw [Int.neg_gcd]; exact h3, ?_⟩
    rw [← hd]; exact h4
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, by rw [Int.neg_gcd]; exact h3, ?_⟩
    rw [hd, neg_neg]; exact h4

theorem M1nu_neg_one (L A0 Y : ℝ) : M1nu L A0 Y (-1) = M1 L A0 Y := by
  ext θ
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-((-1 : ℤ) : ℝ) * θ) ∈ M1 L A0 Y) ↔ θ ∈ M1 L A0 Y
  have e : -((-1 : ℤ) : ℝ) * θ = θ := by push_cast; ring
  rw [e]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rwa [Int.fract_eq_self.2 ⟨h0, h1⟩] at h2
  · intro h
    have h' := h
    obtain ⟨h0, h1, -⟩ := h'
    exact ⟨h0, h1, by rwa [Int.fract_eq_self.2 ⟨h0, h1⟩]⟩

theorem M1nu_one (L A0 Y : ℝ) : M1nu L A0 Y 1 = M1 L A0 Y := by
  ext θ
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-((1 : ℤ) : ℝ) * θ) ∈ M1 L A0 Y) ↔ θ ∈ M1 L A0 Y
  have e1 : -((1 : ℤ) : ℝ) * θ = -θ := by push_cast; ring
  have hf : Int.fract (-θ) = -θ + ((-⌊-θ⌋ : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  have hf0 : 0 ≤ -θ + ((-⌊-θ⌋ : ℤ) : ℝ) := hf ▸ Int.fract_nonneg _
  have hf1 : -θ + ((-⌊-θ⌋ : ℤ) : ℝ) < 1 := hf ▸ Int.fract_lt_one _
  rw [e1, hf]
  simp only [M1, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, -, -, h2⟩
    exact ⟨h0, h1, (key θ (-⌊-θ⌋) L A0 Y).1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, hf0, hf1, (key θ (-⌊-θ⌋) L A0 Y).2 h2⟩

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

theorem cmpNu_zero (L A0 Y : ℝ) (ν : ℤ) :
    cmpNu L A0 Y ν 0 = ((MeasureTheory.volume (M1nu L A0 Y ν)).toReal : ℂ) := by
  unfold cmpNu
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero]
  rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]
  rfl

theorem envNu_zero (k : Kern) (ν : ℤ) (z z' : Vec) (a b : ℕ) : envNu k ν z z' 0 a b = 0 := by
  unfold envNu
  split_ifs <;> simp

theorem envNu_ndvd (k : Kern) (ν : ℤ) (a b : ℕ) : envNu k ν (1, 0) (0, 3) 2 a b = 0 := by
  unfold envNu
  rw [ite_eq_right (by unfold Count.det; decide)]

theorem envNu_val : envNu ⟨1, 2, fun _ => 1, id, fun _ => 0⟩ 2 (1, 0) (0, 6) 2 1 1 = -3 / 2 := by
  have hd : Count.det (1, 0) (0, 6) = 6 := by unfold Count.det; decide
  unfold envNu
  simp only [hd]
  norm_num

theorem lineZ_val : lineZ 5 3 2 = some 4 := by
  unfold lineZ
  rw [ite_eq_right (by decide)]
  congr 1
  rw [mul_inv_eq_iff_eq_mul₀ (by decide)]
  decide

theorem ellP_val1 : ellP 5 2 7 3 = some 3 := by
  unfold ellP lineP
  rw [ite_eq_right (by decide)]
  congr 1
  rw [mul_inv_eq_iff_eq_mul₀ (by decide)]
  decide

theorem ellP_val2 : ellP 7 2 7 3 = none := by
  unfold ellP lineP
  rw [ite_eq_left (by decide)]

theorem SL3_card : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  decide

theorem SL3_none :
    (Finset.univ.filter
      (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => ellSL 3 1 g0 = none)).card = 6 := by
  decide

theorem pins : Engine.DefsPins := by
  refine ⟨fun _ _ => rfl, ?_, lineZ_val, ellP_val1, ellP_val2, fun _ _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, M1nu_neg_one, M1nu_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SL3_card, SL3_none,
    envNu_zero, envNu_ndvd, envNu_val, cmpNu_zero, measurableSet_M1, measurableSet_M1nu⟩
  · intro p x; simp [lineZ]
  · decide
  · decide
  · decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide
  · unfold Cnu Primitive; decide

end EnginePinsProof
end


-- 原模块 RootEdgesProof461
section
namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory

 theorem analyticEdges461 : AnalyticEdgePins461 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact integral_undef hf
  · norm_num
  · norm_num
  · intro x hx
    exact ⟨Real.rpow_def_of_neg hx _, Real.rpow_def_of_neg hx _⟩
  · rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  · rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  · intro x
    rw [← Real.log_abs x]
    exact Real.log_nonpos_iff (abs_nonneg x)
  · exact Real.log_zero
  · exact Real.log_one
  · simp
  · intro x a hx
    exact Real.rpow_def_of_nonpos hx a
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 0 < Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      have h1 : (1 : ℝ) ≤ Real.log x := by simpa using h
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h1
    exact ⟨hxpos, hlog, Real.rpow_pos_of_pos hxpos _, Real.rpow_pos_of_pos hxpos _⟩
  · intro K0 hK0 X hX
    constructor
    · exact (Real.exp_mul _ _).symm
    · exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  · omega
  · intro n hn
    omega

 theorem emptyScale461 : EmptyScalePin461 := by
  intro X k hk G hG Dd hD hwindow
  have hnat : (0 : ℝ) ≤ Dd := Nat.cast_nonneg Dd
  linarith [hwindow.2]

 theorem rootHypExact461 : RootHypExact := by
  unfold RootHypExact
  intros
  rfl
end EngineRoot
end


-- 原模块 RootPins
section
namespace EngineRoot
open Reg Count Dirty Engine Matrix

open Classical in
/-- Closed conclusions specifying list compatibility, kernel convention, finite values,
completion independence, integer-root compatibility, and totalized boundary values. -/
def Pins : Prop :=
  (∀ (X : Data) (x y : State (setup X)),
    (JoinedG X (grp x) (grp y) ↔ Joined (setup X) x y) ∧
    DprodG X (grp x) (grp y) = Dprod X x y ∧
    aprodG X (grp x) (grp y) = aprod X x y ∧
    bprodG X (grp x) (grp y) = bprod X x y) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    KK X k L A0 ν A B x y = kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y ∧
    KK X k L A0 ν A B x y =
      if JoinedG X (grpA x) (grpA y) then
        (edgeC X : ℂ) * PsiNu k L A0 ν (posA x) (posA y)
          (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
      else 0) ∧
  boxPts (1/16) 1 = {(1,1), (1,2)} ∧
  (∃ (X : Data) (x : AState X (1/8) 1),
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    posA x = (2,1) ∧ (grpA x).card = 1 ∧ (∀ q ∈ grpA x, val q = 2)) ∧
  (∀ (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X)) (c d : ℤ),
    Primitive P → 0 < P.1 → P.1*d-P.2*c=1 →
    (GoodA X k ν P G ↔ Test1r X k G (-(ν:ℝ)*c/P.1) ∧ Test2r X G (-(ν:ℝ)*c/P.1))) ∧
  (∀ (ν u c v d : ℤ) (A B : ℝ) (z : Vec),
    A ≠ 0 → B ≠ 0 → u ≠ 0 → u*d-v*c=1 →
    gEr ν A B ((u:ℝ)/A) ((v:ℝ)/B) ((c:ℝ)/u) z =
      (((gE ν u c v d z).1:ℝ), ((gE ν u c v d z).2:ℝ))) ∧
  Zset 1 1 1 1 1 1 0 = {(1,-1), (1,0)} ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ),
    momentA X k L A0 ν A B 0 = ((C (setup X)^2 : ℝ):ℂ) * Fintype.card (AState X A B)) ∧
  MeasureTheory.volume rootBox = 15 ∧
  boxPts 0 1 = {(0,1)} ∧ boxPts (1/16) 0 = {(1,0)} ∧ boxPts 0 0 = ∅ ∧
  (∀ A B : ℝ, A < 0 ∨ B < 0 → boxPts A B = ∅) ∧
  boxPts (1/10) (3/4) = {(1,1)} ∧ boxPts (1/100) 1 = ∅ ∧
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), T < 1 → Zset ν A B T s t0 r = ∅) ∧
  (∀ (ν : ℤ) (A B s t0 r : ℝ) (z : Vec), A*s=0 →
    gEr ν A B s t0 r z = (0, B*t0*tau ((ν:ℝ)*r) z)) ∧
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), 0 < A → A*s=0 → Zset ν A B T s t0 r = ∅) ∧
  Zset 1 0 1 1 1 1 0 = {(1,-1),(1,0),(1,1)} ∧
  (∀ (X : Data) (A B : ℝ), (∃ i : Fin X.K, (P X i).card < X.J+1) → IsEmpty (AState X A B)) ∧
  (∀ (X : Data), (∃ i : Fin X.K, Vb X i = 0) → edgeC X = 0) ∧
  (∀ (ν : ℤ) (P : Vec), P.1=0 → -(ν:ℝ)*(3:ℤ)/P.1=0) ∧
  (∀ q : ℝ, (0:ℝ)/q = 0) ∧ (∀ q : ℝ, q/0=0) ∧
  (0:ℝ)^(0:ℝ)=1 ∧ (0:ℝ)^(1/5:ℝ)=0 ∧ (0:ℝ)^(-7/10:ℝ)=0 ∧
  (0:ℝ)^(-1/20:ℝ)=0 ∧ (0:ℝ)^(-1/4000:ℝ)=0 ∧
  (⌊(-1:ℝ)⌋₊ : ℕ)=0 ∧ (⌈(-1:ℝ)⌉₊ : ℕ)=0 ∧
  (⌊(3/2:ℝ)⌋₊ : ℕ)=1 ∧ (⌈(3/2:ℝ)⌉₊ : ℕ)=2 ∧
  (7:ℤ)/0=0 ∧ (7:ℤ)/2=3 ∧ (-7:ℤ)/2 = -4

end EngineRoot
end


-- 原模块 RootGoodPinsProof
section
namespace RootGoodPinsProof
open Reg Count Dirty Engine EngineRoot

theorem dist_shift (x : ℝ) (n : ℤ) : dZ (x+n) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem dist_mul_shift (m : ℤ) (x : ℝ) (n : ℤ) : dZ ((m:ℝ)*(x+n)) = dZ ((m:ℝ)*x) := by
  rw [show (m:ℝ)*(x+n) = (m:ℝ)*x + ((m*n:ℤ):ℝ) by push_cast; ring, dist_shift]

theorem test1_shift (X : Data) (k : Kern) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    Test1r X k G (x+n) ↔ Test1r X k G x := by
  unfold Test1r
  have hh : ∀ a b : ℕ, dZ ((a:ℝ)*b*(x+n)) = dZ ((a:ℝ)*b*x) := by
    intro a b
    simpa only [Int.cast_mul, Int.cast_natCast] using dist_mul_shift ((a:ℤ)*b) x n
  simp only [hh]

theorem test2_shift (X : Data) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    Test2r X G (x+n) ↔ Test2r X G x := by
  unfold Test2r
  have hh : ∀ (a b c : ℕ), dZ (((a:ℝ)-b)*c*(x+n)) = dZ (((a:ℝ)-b)*c*x) := by
    intro a b c
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      dist_mul_shift (((a:ℤ)-b)*c) x n
  simp only [Int.cast_natCast, hh]

theorem good_fixed (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X))
    (c d : ℤ) (_hp : Primitive P) (hu : 0 < P.1) (h : P.1*d-P.2*c=1) :
    GoodA X k ν P G ↔ Test1r X k G (-(ν:ℝ)*c/P.1) ∧ Test2r X G (-(ν:ℝ)*c/P.1) := by
  constructor
  · rintro ⟨c',d',h',h1,h2⟩
    let n : ℤ := -(ν)*(d*c'-c*d')
    have hc : c'-c = P.1*(d*c'-c*d') := by
      linear_combination c * h' - c' * h
    have hu' : (P.1:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
    have hr : -(ν:ℝ)*c'/P.1 = -(ν:ℝ)*c/P.1+(n:ℝ) := by
      have hc' : (c':ℝ)-c = (P.1:ℝ)*((d:ℝ)*c'-c*d') := by exact_mod_cast hc
      dsimp [n]
      push_cast
      field_simp
      linear_combination -(ν:ℝ)*hc'
    rw [hr] at h1 h2
    exact ⟨(test1_shift X k G _ n).1 h1, (test2_shift X G _ n).1 h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨c,d,h,h1,h2⟩

theorem integer_root (ν u c v d : ℤ) (A B : ℝ) (z : Vec)
    (hA : A≠0) (hB : B≠0) (hu : u≠0) (h : u*d-v*c=1) :
    gEr ν A B ((u:ℝ)/A) ((v:ℝ)/B) ((c:ℝ)/u) z =
      (((gE ν u c v d z).1:ℝ), ((gE ν u c v d z).2:ℝ)) := by
  have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  have hR : (u:ℝ)*d-(v:ℝ)*c=1 := by exact_mod_cast h
  apply Prod.ext
  · simp only [gEr, gE, tau]
    push_cast
    field_simp
  · simp only [gEr, gE, tau]
    push_cast
    field_simp
    linear_combination (ν:ℝ)*(z.2:ℝ)*hR
end RootGoodPinsProof
end


-- 原模块 RootFinitePinsProof
section
namespace RootFinitePinsProof
open Reg Count Dirty Engine EngineRoot Matrix

 theorem boxsmall : boxPts (1/16) 1 = {(1,1),(1,2)} := by
  have hh : Finset.Icc (1:ℤ) 2 = {1,2} := by decide
  norm_num [boxPts,hh,Finset.filter_insert,Finset.filter_singleton,Primitive]
 theorem boxzeroA : boxPts 0 1 = {(0,1)} := by
  have hh : Finset.Icc (1:ℤ) 2 = {1,2} := by decide
  norm_num [boxPts,hh,Finset.filter_insert,Finset.filter_singleton,Primitive]
 theorem boxzeroB : boxPts (1/16) 0 = {(1,0)} := by
  norm_num [boxPts,Primitive]
 theorem boxzero : boxPts 0 0 = ∅ := by
  norm_num [boxPts,Primitive]
 theorem boxfraction : boxPts (1/10) (3/4) = {(1,1)} := by
  norm_num [boxPts,Primitive]
 theorem boxtiny : boxPts (1/100) 1 = ∅ := by
  norm_num [boxPts,Primitive]
 theorem boxneg (A B : ℝ) (h : A<0 ∨ B<0) : boxPts A B = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz,-⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
  have ha1' : A ≤ (z.1:ℝ) := Int.ceil_le.mp ha1
  have ha2' : (z.1:ℝ) ≤ 16*A := Int.le_floor.mp ha2
  have hb1' : B ≤ (z.2:ℝ) := Int.ceil_le.mp hb1
  have hb2' : (z.2:ℝ) ≤ 2*B := Int.le_floor.mp hb2
  rcases h with h|h <;> linarith

 theorem zsmall : Zset 1 1 1 1 1 1 0 = {(1,-1),(1,0)} := by
  classical
  ext z
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_Icc] at ha hb
    norm_num at ha hb
    rcases z with ⟨a,b⟩
    dsimp at ha hb
    rcases ha with ⟨ha1,ha2⟩
    rcases hb with ⟨hb1,hb2⟩
    interval_cases a <;> interval_cases b <;>
      norm_num [Zset,gEr,tau,Cnu,Primitive] at *
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num [Zset,gEr,tau,Cnu,Primitive]

 theorem zzeroA : Zset 1 0 1 1 1 1 0 = {(1,-1),(1,0),(1,1)} := by
  classical
  ext z
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_Icc] at ha hb
    norm_num at ha hb
    rcases z with ⟨a,b⟩
    dsimp at ha hb
    rcases ha with ⟨ha1,ha2⟩
    rcases hb with ⟨hb1,hb2⟩
    interval_cases a <;> interval_cases b <;>
      norm_num [Zset,gEr,tau,Cnu,Primitive] at *
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> norm_num [Zset,gEr,tau,Cnu,Primitive]

 theorem zsmallT (ν : ℤ) (A B T s t0 r : ℝ) (h : T<1) : Zset ν A B T s t0 r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ hz
  obtain ⟨hm,hc,-⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  rw [Finset.mem_Icc] at ha hb
  have hf : ⌊T⌋ < (1:ℤ) := Int.floor_lt.mpr (by simpa using h)
  have ha0 : a=0 := by omega
  have hb0 : b=0 := by omega
  subst a; subst b
  norm_num [Cnu,Primitive] at hc

 theorem grootzero (ν : ℤ) (A B s t0 r : ℝ) (z : Vec) (h : A*s=0) :
    gEr ν A B s t0 r z = (0,B*t0*tau ((ν:ℝ)*r) z) := by simp [gEr,h]
 theorem zzeros (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0<A) (h : A*s=0) :
    Zset ν A B T s t0 r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := (Finset.mem_filter.mp hz).2.2.1
  simp only [gEr,h,zero_mul] at hh
  linarith

 theorem vol : MeasureTheory.volume rootBox = 15 := by
  change (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod]
  norm_num [Real.volume_Icc,Real.volume_Ico]

 theorem zeroMoment (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    momentA X k L A0 ν A B 0 = ((C (setup X)^2:ℝ):ℂ)*Fintype.card (AState X A B) := by
  classical
  simp [momentA]
end RootFinitePinsProof
end


-- 原模块 RootStatePinsProof
section
namespace RootStatePinsProof
open Reg Count Dirty Engine EngineRoot

noncomputable def point : PositionSet 0 where
  points := {e1}
  primitive := by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [Primitive,e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z; subst z'
    norm_num [tau,e1]

noncomputable def fixture : Data where
  K := 1
  J := 0
  band := fun _ => {2}
  w := fun _ => 0
  ρ := 0
  Zz := point
  W := ⟨fun _ => (0,1), by
    intro z
    have hz : z.val=e1 := by simpa [point] using z.property
    simp [hz,det,e1]⟩

noncomputable def site : Site fixture := ⟨⟨0,by decide⟩,2,by change 2 ∈ ({2}:Finset ℕ).filter Nat.Prime; norm_num⟩

noncomputable def state : AState fixture (1/8) 1 :=
  ⟨(⟨(2,1),by norm_num [boxPts,Primitive]⟩,{site}),by
    constructor
    · change ∀ i : Fin fixture.K, (({site}:Finset (Site fixture)).filter (fun q => q.1=i)).card = 1
      intro i
      have hi : i=site.1 := by
        haveI : Subsingleton (Fin fixture.K) := by change Subsingleton (Fin 1); infer_instance
        exact Subsingleton.elim _ _
      have hf : (({site}:Finset (Site fixture)).filter (fun q => q.1=i)) = {site} := by
        apply Finset.filter_eq_self.mpr
        intro q hq
        have hq' : q=site := Finset.mem_singleton.mp hq
        subst q
        exact hi.symm
      exact (congrArg Finset.card hf).trans (Finset.card_singleton site)
    · intro q hq
      simp only [Finset.mem_singleton] at hq
      subst q
      change (2:ℤ) ∣ 2
      decide⟩

theorem instance_pin : ∃ (X : Data) (x : AState X (1/8) 1),
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    posA x = (2,1) ∧ (grpA x).card = 1 ∧ (∀ q ∈ grpA x, val q = 2) := by
  refine ⟨fixture,state,rfl,rfl,fun _=>rfl,fun _=>rfl,rfl,rfl,fun _=>rfl,rfl,?_,?_⟩
  · simp [grpA,state]
  · intro q hq
    have hq' : q=site := by simpa [grpA,state] using hq
    subst q
    rfl

theorem no_states (X : Data) (A B : ℝ) (h : ∃ i : Fin X.K, (P X i).card < X.J+1) :
    IsEmpty (AState X A B) := by
  classical
  refine ⟨fun x => ?_⟩
  obtain ⟨i,hi⟩ := h
  let S := (grpA x).filter (fun q => q.1=i)
  have hS : S.card = X.J+1 := x.property.1 i
  have hs : S.image (fun q=>val q) ⊆ P X i := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hqi := (Finset.mem_filter.mp hq).2
    have hqp := q.2.property
    simpa only [val,hqi] using hqp
  have hinj : Set.InjOn (fun q : Site X => val q) (S : Set (Site X)) := by
    intro q hq q' hq' he
    have hqi := (Finset.mem_filter.mp hq).2
    have hqi' := (Finset.mem_filter.mp hq').2
    rcases q with ⟨j,p⟩
    rcases q' with ⟨j',p'⟩
    dsimp at hqi hqi' he
    subst j; subst j'
    have hp : p=p' := Subtype.ext he
    subst p'
    rfl
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj,hS] at hc
  omega

theorem edgezero (X : Data) (h : ∃ i : Fin X.K, Vb X i=0) : edgeC X=0 := by
  classical
  obtain ⟨i,hi⟩ := h
  unfold edgeC
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end RootStatePinsProof
end


-- 原模块 RootPinsProof
section
namespace RootPinsProof
open Reg Count Dirty Engine EngineRoot Matrix
open RootGoodPinsProof RootFinitePinsProof RootStatePinsProof

theorem listpin (X : Data) (x y : State (setup X)) :
    (JoinedG X (grp x) (grp y) ↔ Joined (setup X) x y) ∧
    DprodG X (grp x) (grp y) = Dprod X x y ∧
    aprodG X (grp x) (grp y) = aprod X x y ∧
    bprodG X (grp x) (grp y) = bprod X x y := ⟨Iff.rfl,rfl,rfl,rfl⟩

open Classical in
theorem kernelpin (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) :
    KK X k L A0 ν A B x y = kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y ∧
    KK X k L A0 ν A B x y =
      if JoinedG X (grpA x) (grpA y) then
        (edgeC X : ℂ) * PsiNu k L A0 ν (posA x) (posA y)
          (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
      else 0 := by
  classical
  refine ⟨rfl,?_⟩
  unfold KK kNuRaw kNuComp PsiNu
  split_ifs <;> ring

theorem pins : EngineRoot.Pins := by
  classical
  refine ⟨listpin,kernelpin,boxsmall,instance_pin,good_fixed,integer_root,zsmall,zeroMoment,vol,
    boxzeroA,boxzeroB,boxzero,boxneg,boxfraction,boxtiny,zsmallT,grootzero,zzeros,zzeroA,
    no_states,edgezero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ν P h; simp [h]
  · intro q; simp
  · intro q; simp
  all_goals norm_num

end RootPinsProof
end


-- 原模块 RootNonvac
section
namespace EngineRoot
open Reg Count Dirty Engine
/-- A nontrivial member of a real-root set satisfying all Z domain bounds. -/
def ZNonvac : Prop :=
  (1:ℤ) ≠ 0 ∧ (0:ℝ)<1 ∧ (1:ℝ)≤1 ∧ (1:ℝ)≤16 ∧ (1:ℝ)≤2 ∧
  (0:ℝ)≤0 ∧ (0:ℝ)<1 ∧ Zset 1 1 1 1 1 1 0 = {(1,-1),(1,0)} ∧
  (1,-1) ∈ Zset 1 1 1 1 1 1 0 ∧ (1,-1) ≠ e1
/-- Fixed parameters K0=40, κ=θ=1/10, A0=3, E0=1, Cflat=1040,
Cmain=1/4; evaluation at L=f=1, J=R=1. This does not claim a threshold for A. -/
def ANonvac : Prop :=
  1 ≤ (40:ℕ) ∧ (0:ℝ)<1/10 ∧ (0:ℝ)<1/10 ∧ 2*(1/10:ℝ)+3*(1/10:ℝ)<1 ∧
  (0:ℝ)<1 ∧ (1:ℝ)+1<3 ∧ 2*(1:ℝ)+2≤(1/10:ℝ)*40 ∧
  20*((40:ℝ)+3*3+1+2)≤1040 ∧ (0:ℝ)<1/4 ∧
  (⌊(1:ℝ)^(1/10:ℝ)⌋₊:ℕ)=1 ∧ (⌈(1:ℝ)^((1/10:ℝ)+2*(1/10:ℝ))⌉₊:ℕ)=1 ∧
  (1:ℝ)^(1040:ℝ)=1 ∧
  (1:ℝ)*(((1:ℝ)+1)^(40:ℕ))⁻¹ = 1/1099511627776 ∧
  (1:ℝ)^(4*(1:ℝ)*40+1)=1 ∧
  (1/4:ℝ)*((1:ℝ)^((1/10:ℝ)-3)+Real.sqrt ((1:ℝ)*(((1:ℝ)+1)^(40:ℕ))⁻¹)+
    (1:ℝ)^((1:ℝ)*40+3*3+1)*(1:ℝ)^(-(1/20:ℝ)))=2097153/4194304 ∧
  Real.exp 1 ^ (-(1/4000:ℝ)) = Real.exp (-(1/4000:ℝ)) ∧
  Real.exp 1 ^ (-(1/4000:ℝ)) ≤ (1:ℝ)^(-(2*(1:ℝ)*1)) ∧
  (1:ℝ)^(-(1:ℝ))=1
end EngineRoot
end


-- 原模块 RootNonvacProof
section
namespace RootNonvacProof
open Reg Count Dirty Engine EngineRoot

theorem z (h : EngineRoot.Pins) : ZNonvac := by
  rcases h with ⟨_,_,_,_,_,_,hz,_⟩
  unfold ZNonvac
  rw [hz]
  norm_num [e1]

theorem a : ANonvac := by
  unfold ANonvac
  have hs : Real.sqrt ((1:ℝ)/1099511627776)=1/1048576 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have he : Real.exp 1 ^ (-(1/4000:ℝ)) = Real.exp (-(1/4000:ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have he' : Real.exp (-(1/4000:ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  norm_num [hs,he,he']

end RootNonvacProof
end


-- 原模块 RootEmptyProof461
section
namespace EngineRoot
open Reg Count Dirty Engine Matrix MeasureTheory

namespace EdgeProof461

/-- Adapted from closed Dirty R271Gen.card_sdiff_band. -/
theorem diff_card (X : Data) (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) (i : Fin X.K) :
    ((G \ H).filter (fun p => p.1 = i)).card = 1 := by
  classical
  have hsub : (G ∩ H).filter (fun p => p.1 = i) ⊆ G.filter (fun p => p.1 = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => p.1 = i) =
      G.filter (fun p => p.1 = i) \ (G ∩ H).filter (fun p => p.1 = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hg : (G.filter (fun p => p.1 = i)).card = X.J + 1 := hG i
  have hj : ((G ∩ H).filter (fun p => p.1 = i)).card = X.J := hJ i
  rw [heq, Finset.card_sdiff_of_subset hsub, hg, hj]
  omega

/-- The joined intersection is an omission of its first list. -/
theorem omission (X : Data) (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) : IsOmission X G (DprodG X G H) := by
  classical
  have h : ∀ i : Fin X.K, ∃ a : Site X, (G \ H).filter (fun p => p.1 = i) = {a} :=
    fun i => Finset.card_eq_one.1 (diff_card X G H hG hJ i)
  choose o ho using h
  have hmem : ∀ i, o i ∈ G \ H ∧ (o i).1 = i := by
    intro i
    have hm : o i ∈ (G \ H).filter (fun p => p.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 hm
  have himg : G \ H = Finset.univ.image o := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hq
      refine ⟨q.1, ?_⟩
      have hm : q ∈ (G \ H).filter (fun p => p.1 = q.1) := Finset.mem_filter.2 ⟨hq, rfl⟩
      rw [ho] at hm
      exact (Finset.mem_singleton.1 hm).symm
    · rintro ⟨i, rfl⟩
      exact (hmem i).1
  refine ⟨o, fun i => ⟨(Finset.mem_sdiff.1 (hmem i).1).1, (hmem i).2⟩, ?_⟩
  have key : G ∩ H = G \ Finset.univ.image o := by
    rw [← himg]
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold DprodG
  rw [key]

theorem env_zero (k : Kern) (z z' : Vec) (Dd a b : ℕ)
    (hh : ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)) : env k z z' Dd a b = 0 := by
  unfold env
  by_cases hd : (Dd : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_right hh]
    simp
  · rw [ite_eq_right hd]

theorem envNu_zero (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ)
    (hh : ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)) : envNu k ν z z' Dd a b = 0 := by
  unfold envNu
  by_cases hd : (Dd : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_right hh]
    simp
  · rw [ite_eq_right hd]

theorem raw_zero (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : kNuRaw X k ν A B = 0 := by
  classical
  funext s t
  unfold kNuRaw
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · rw [ite_eq_left hj]
    have ho := omission X (grpA s) (grpA t) s.2.1 hj
    have hh := hn (grpA s) s.2.1 _ ho
    rw [PsiRawNu, envNu_zero k ν _ _ _ _ _ hh]
    simp
  · rw [ite_eq_right hj]
    rfl

theorem comp_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : kNuComp X k L A0 ν A B = 0 := by
  classical
  funext s t
  unfold kNuComp
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · rw [ite_eq_left hj]
    have ho := omission X (grpA s) (grpA t) s.2.1 hj
    have hh := hn (grpA s) s.2.1 _ ho
    rw [PsiCompNu, envNu_zero k ν _ _ _ _ _ hh]
    simp
  · rw [ite_eq_right hj]
    rfl

theorem arith_matrix_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hn : NoOmissionWindow461 X k) : AAnu X k L A0 ν A B = 0 := by
  classical
  have hr := raw_zero X k ν A B hn
  have hc := comp_zero X k L A0 ν A B hn
  funext s t
  simp [AAnu, KK, hr, hc]

theorem arith_moment_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (n : ℕ)
    (hn : NoOmissionWindow461 X k) (hnp : n ≠ 0) : momentA X k L A0 ν A B n = 0 := by
  classical
  have ha := arith_matrix_zero X k L A0 ν A B hn
  simp [momentA, ha, zero_pow hnp]

theorem model_matrix_zero (X : Data) (k : Kern) (hn : NoOmissionWindow461 X k) :
    AAAof (setup X) (Good X k) (kPsi X k) = 0 := by
  classical
  funext s t
  unfold AAAof
  by_cases hh : Joined (setup X) s t ∧ Good X k s ∧ Good X k t
  · rw [ite_eq_left hh]
    have hj : JoinedG X (grp s) (grp t) := hh.1
    have ho := omission X (grp s) (grp t) s.2 hj
    have hno := hn (grp s) s.2 _ ho
    change ¬ (k.d0 ≤ (Dprod X s t : ℝ) ∧ (Dprod X s t : ℝ) < 2 * k.d0) at hno
    rw [kPsi, Psi, env_zero k _ _ _ _ _ hno]
    simp
  · rw [ite_eq_right hh]
    rfl

theorem model_sum_zero (X : Data) (k : Kern) (n : ℕ)
    (hn : NoOmissionWindow461 X k) (hnp : n ≠ 0) : sumG X k n = 0 := by
  classical
  have ha := model_matrix_zero X k hn
  simp [sumG, ha, momentG, Aom, zero_pow hnp]

end EdgeProof461

theorem emptyWindow461 : EmptyWindow461 := by
  classical
  intro X k ν A B L A0 n hn hn1
  have hn0 : n ≠ 0 := by omega
  refine ⟨EdgeProof461.arith_moment_zero X k L A0 ν A B n hn hn0, ?_, ?_⟩
  · intro T s t0 r Xr hroot
    rcases hroot with ⟨Z, W, hZ, rfl⟩
    apply EdgeProof461.model_sum_zero _ k n _ hn0
    exact hn
  · intro T Xf hf
    have hz : ∀ p ∈ rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n = 0 := by
      intro p hp
      rcases hp with ⟨hs, ht, hr⟩
      rcases hf p.1 p.2.1 p.2.2 hs.1 hs.2 ht.1 ht.2 hr.1 hr.2 with ⟨Z, W, hZ, hX⟩
      rw [hX]
      apply EdgeProof461.model_sum_zero _ k n _ hn0
      exact hn
    have hEq : Set.EqOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n)
        (fun _ => (0 : ℝ)) rootBox := hz
    constructor
    · exact (integrableOn_congr_fun hEq (measurableSet_Icc.prod
          (measurableSet_Icc.prod measurableSet_Ico))).2 integrableOn_zero
    · have hm : MeasurableSet rootBox := measurableSet_Icc.prod
          (measurableSet_Icc.prod measurableSet_Ico)
      calc
        (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = ∫ _p in rootBox, (0 : ℝ) :=
          setIntegral_congr_fun hm hEq
        _ = 0 := by simp

end EngineRoot
end


-- 原模块 RootANonvacProof
section
namespace RootANonvacProof
open Reg Count Dirty Engine EngineRoot

theorem a : ANonvac := by
  unfold ANonvac
  have hs : Real.sqrt ((1:ℝ)/1099511627776)=1/1048576 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have he : Real.exp 1 ^ (-(1/4000:ℝ)) = Real.exp (-(1/4000:ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have he' : Real.exp (-(1/4000:ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  norm_num [hs,he,he']

end RootANonvacProof
end


-- 原模块 RootHypProof461
section
namespace EngineRoot

theorem rootHypCertificate461 : RootHypExact := by
  unfold RootHypExact
  intros
  rfl

end EngineRoot
end


-- 原模块 RootZGeometry
section
namespace RootZGeometry
open Classical
open Reg Count Dirty Engine EngineRoot

/-- The positive horizontal scale suffices for the ratio bounds. -/
theorem scaled_tau_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r) :
    1 ≤ s * tau ((ν : ℝ) * r) z ∧ s * tau ((ν : ℝ) * r) z ≤ 16 := by
  have h := (Finset.mem_filter.mp hz).2
  have hl : A * 1 ≤ A * (s * tau ((ν : ℝ) * r) z) := by
    simpa only [gEr, mul_one, mul_assoc] using h.2.1
  have hu : A * (s * tau ((ν : ℝ) * r) z) ≤ A * 16 := by
    simpa only [gEr, mul_assoc, mul_comm A 16] using h.2.2.1
  exact ⟨(mul_le_mul_iff_right₀ hA).mp hl, (mul_le_mul_iff_right₀ hA).mp hu⟩

theorem primitive_mem (ν : ℤ) (A B T s t0 r : ℝ) (z : Vec)
    (hz : z ∈ Zset ν A B T s t0 r) : Primitive z :=
  (Finset.mem_filter.mp hz).2.1.1

theorem root_mem (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hT : 1 ≤ T) (hs : 1 ≤ s) (hsu : s ≤ 16) (ht : 1 ≤ t0) (htu : t0 ≤ 2) :
    e1 ∈ Zset ν A B T s t0 r := by
  have hf : (1 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hAz : A ≤ A * s := by nlinarith
  have hAu : A * s ≤ 16 * A := by nlinarith
  have hBz : B ≤ B * t0 := by nlinarith
  have hBu : B * t0 ≤ 2 * B := by nlinarith
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, hf⟩
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, by dsimp [e1]; omega⟩
  · simpa [Cnu, Primitive, e1, gEr, tau] using And.intro hAz (And.intro hAu (And.intro hBz hBu))

theorem ratio_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hs : 0 < s)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r)
    (z' : Vec) (hz' : z' ∈ Zset ν A B T s t0 r) :
    (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
    tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16 := by
  obtain ⟨hl, hu⟩ := scaled_tau_bounds ν A B T s t0 r hA z hz
  obtain ⟨hl', hu'⟩ := scaled_tau_bounds ν A B T s t0 r hA z' hz'
  have hp : 0 < tau ((ν : ℝ) * r) z := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hn)
    linarith
  have hab : tau ((ν : ℝ) * r) z ≤ 16 * tau ((ν : ℝ) * r) z' := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  have hba : tau ((ν : ℝ) * r) z' ≤ 16 * tau ((ν : ℝ) * r) z := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr hba⟩

/-- A fixed Bezout completion works for every primitive integer vector. -/
def bezoutCompanion (z : Vec) : Vec := (-Int.gcdB z.1 z.2, Int.gcdA z.1 z.2)

theorem bezout_det (z : Vec) (hz : Primitive z) : det z (bezoutCompanion z) = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  simpa [det, bezoutCompanion, sub_neg_eq_add] using h.symm

theorem exists_root_data (ν : ℤ) (A B T s t0 r : ℝ)
    (he : e1 ∈ Zset ν A B T s t0 r)
    (hp : ∀ z ∈ Zset ν A B T s t0 r, Primitive z)
    (hr : ∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
      tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16)
    (X : Data) : ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr := by
  let P : PositionSet ((ν : ℝ) * r) := ⟨Zset ν A B T s t0 r, hp, he, hr⟩
  let W : CompanionChoice P :=
    ⟨fun z => bezoutCompanion z.val, fun z => bezout_det z.val (hp z.val z.property)⟩
  exact ⟨⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, P, W⟩, P, W, rfl, rfl⟩

end RootZGeometry
end


-- 原模块 RootZCompanions
section
namespace RootZCompanions
open Reg Count Dirty Engine EngineRoot

/-- A position set excludes the totalized-division edge at every point. -/
theorem tau_ne_zero {ρ : ℝ} (P : PositionSet ρ) (z : P.Pos) : tau ρ z.val ≠ 0 := by
  intro hz
  have h := (P.ratio_bounds z.val z.property z.val z.property).1
  rw [hz] at h
  norm_num at h

/-- The two determinant-one completions differ by an integer multiple of z. -/
theorem companion_coordinates (z a b : Vec) (ha : det z a = 1) (hb : det z b = 1) :
    b.1 = a.1 + det b a * z.1 ∧ b.2 = a.2 + det b a * z.2 := by
  dsimp [det] at *
  constructor
  · linear_combination a.1 * hb - b.1 * ha
  · linear_combination a.2 * hb - b.2 * ha

/-- The sign of the shift is fixed by det(b,a). -/
theorem lift_difference {ρ : ℝ} (P : PositionSet ρ) (W W' : CompanionChoice P)
    (z : P.Pos) : r_z W' z = r_z W z + (det (W'.w z) (W.w z) : ℝ) := by
  obtain ⟨h1,h2⟩ := companion_coordinates z.val (W.w z) (W'.w z)
    (W.det_one z) (W'.det_one z)
  have h1R : ((W'.w z).1 : ℝ) = ((W.w z).1 : ℝ) +
      (det (W'.w z) (W.w z) : ℝ) * (z.val.1 : ℝ) := by exact_mod_cast h1
  have h2R : ((W'.w z).2 : ℝ) = ((W.w z).2 : ℝ) +
      (det (W'.w z) (W.w z) : ℝ) * (z.val.2 : ℝ) := by exact_mod_cast h2
  have ht : tau ρ (W'.w z) = tau ρ (W.w z) +
      (det (W'.w z) (W.w z) : ℝ) * tau ρ z.val := by
    dsimp [tau]
    rw [h1R,h2R]
    ring
  change tau ρ (W'.w z) / tau ρ z.val =
    tau ρ (W.w z) / tau ρ z.val + (det (W'.w z) (W.w z) : ℝ)
  rw [ht, add_div, mul_div_cancel_right₀ _ (tau_ne_zero P z)]

/-- The distance can be expressed using only the fractional part. -/
theorem dZ_int_period (x : ℝ) (n : ℤ) : dZ (x + (n : ℝ)) = dZ x := by
  unfold dZ
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min, Int.fract_add_intCast]

theorem dZ_int_mul_period (x : ℝ) (n m : ℤ) :
    dZ ((m : ℝ) * (x + (n : ℝ))) = dZ ((m : ℝ) * x) := by
  calc
    dZ ((m : ℝ) * (x + (n : ℝ))) = dZ ((m : ℝ) * x + ((m*n : ℤ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = dZ ((m : ℝ) * x) := dZ_int_period _ _

/-- Goodness is invariant under integral changes of the real lift. -/
theorem tests_int_period (X : Data) (k : Kern) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    (Test1r X k G (x + (n : ℝ)) ∧ Test2r X G (x + (n : ℝ))) ↔
    (Test1r X k G x ∧ Test2r X G x) := by
  have hnat (a b : ℕ) : dZ ((a : ℝ) * b * (x + (n : ℝ))) = dZ ((a : ℝ) * b * x) := by
    exact_mod_cast dZ_int_mul_period x n ((a : ℤ) * b)
  have hdiff (a b c : ℕ) :
      dZ (((a : ℝ) - b) * c * (x + (n : ℝ))) = dZ (((a : ℝ) - b) * c * x) := by
    exact_mod_cast dZ_int_mul_period x n (((a : ℤ) - b) * c)
  simp only [Test1r, Test2r, Int.cast_natCast, hnat, hdiff]

end RootZCompanions
end


-- 原模块 RootZInvariant
section
namespace RootZInvariant
open Reg Count Dirty Engine EngineRoot RootZCompanions

/-- Proof fields do not add choices to a position set with fixed points. -/
theorem position_eq {ρ : ℝ} (P Q : PositionSet ρ) (h : P.points = Q.points) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- A change of companions preserves the entire goodness predicate. -/
theorem good_eq (K J : ℕ) (band : Fin K → Finset ℕ) (w : Fin K → ℝ)
    (ρ : ℝ) (P : PositionSet ρ) (W W' : CompanionChoice P) (k : Kern) :
    Good (⟨K,J,band,w,ρ,P,W⟩ : Data) k = Good (⟨K,J,band,w,ρ,P,W'⟩ : Data) k := by
  funext st
  apply propext
  let X : Data := ⟨K,J,band,w,ρ,P,W⟩
  let X' : Data := ⟨K,J,band,w,ρ,P,W'⟩
  change (Test1r X k (grp st) (r_z W (pos st)) ∧ Test2r X (grp st) (r_z W (pos st))) ↔
    (Test1r X k (grp st) (r_z W' (pos st)) ∧ Test2r X (grp st) (r_z W' (pos st)))
  rw [lift_difference P W W' (pos st)]
  exact (tests_int_period X k (grp st) (r_z W (pos st)) _).symm

/-- With the same positions and bands, only the goodness predicate could depend on W. -/
theorem sumG_eq (K J : ℕ) (band : Fin K → Finset ℕ) (w : Fin K → ℝ)
    (ρ : ℝ) (P : PositionSet ρ) (W W' : CompanionChoice P) (k : Kern) (R : ℕ) :
    sumG (⟨K,J,band,w,ρ,P,W⟩ : Data) k R = sumG (⟨K,J,band,w,ρ,P,W'⟩ : Data) k R := by
  unfold sumG
  rw [good_eq K J band w ρ P W W' k]
  rfl

/-- There are no range assumptions in this companion-invariance assertion. -/
theorem root_invariance (X : Data) (ν : ℤ) (A B T s t0 r : ℝ)
    (Xr Xr' : Data) (k : Kern) (R : ℕ)
    (h : IsRootData X ν A B T s t0 r Xr)
    (h' : IsRootData X ν A B T s t0 r Xr') : sumG Xr k R = sumG Xr' k R := by
  obtain ⟨P,W,hP,rfl⟩ := h
  obtain ⟨Q,W',hQ,rfl⟩ := h'
  have hPQ : P = Q := position_eq P Q (hP.trans hQ.symm)
  subst Q
  exact sumG_eq X.K X.J X.band X.w ((ν : ℝ) * r) P W W' k R

end RootZInvariant
end


-- 原模块 RootZProof
section
namespace RootZProof
open Reg Count Dirty Engine EngineRoot

theorem target : EngineRoot.Z := by
  constructor
  · intro ν A B T s t0 r _hν hA hB hT hs hsu ht htu _hr _hru
    have he := RootZGeometry.root_mem ν A B T s t0 r hA hB hT hs hsu ht htu
    have hp := RootZGeometry.primitive_mem ν A B T s t0 r
    have hb := RootZGeometry.ratio_bounds ν A B T s t0 r hA (by linarith)
    exact ⟨he, hp, hb, RootZGeometry.exists_root_data ν A B T s t0 r he hp hb⟩
  · exact RootZInvariant.root_invariance

end RootZProof
end


-- 原模块 RootAProof
section
open Filter Topology Asymptotics

namespace RootAProof

theorem A_holds : EngineRoot.A := by
  intro K0 κ θ A0 E0 Cflat Cmain hK0 hκ hθ hbud hE0 hA0 hKE hC
  have hq0 : 0 < θ + 2 * κ := by linarith
  have ha : 0 < 1 - (θ + 2 * κ) := by linarith
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have ev1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 ≤ L ^ (1 - (θ + 2 * κ)) :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2
  have ev3 : ∀ᶠ L : ℝ in atTop, 3 * |Cmain| * L ^ (-(1 / 2 : ℝ)) < 1 := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 2 by norm_num)).const_mul (3 * |Cmain|)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have ev4 : ∀ᶠ L : ℝ in atTop,
      ‖Real.log L‖ ≤ (1 / (16000 * E0)) * ‖L ^ (1 - (θ + 2 * κ))‖ :=
    (isLittleO_log_rpow_atTop ha).bound (div_pos one_pos (mul_pos (by norm_num) hE0))
  have ev : ∀ᶠ L : ℝ in atTop, ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
    filter_upwards [ev1, ev2, ev3, ev4] with L hL1 hL2 hL3 hL4
    intro J R f hJ hR hf
    have hLpos : 0 < L := by linarith
    have hL0 : 0 ≤ L := hLpos.le
    -- bounds on R
    have hRpos : 0 < R := by rw [hR]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hLpos _)
    have hRle : (R : ℝ) ≤ L ^ (θ + 2 * κ) + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hL0 _)).le
    have hLq1 : 1 ≤ L ^ (θ + 2 * κ) := Real.one_le_rpow hL1 hq0.le
    have hR2 : (R : ℝ) ≤ 2 * L ^ (θ + 2 * κ) := by linarith
    have hqq : L ^ (θ + 2 * κ) * L ^ (1 - (θ + 2 * κ)) = L := by
      rw [← Real.rpow_add hLpos, show θ + 2 * κ + (1 - (θ + 2 * κ)) = 1 by ring, Real.rpow_one]
    have h2Lq : 2 * L ^ (θ + 2 * κ) ≤ L := by
      calc 2 * L ^ (θ + 2 * κ) ≤ L ^ (1 - (θ + 2 * κ)) * L ^ (θ + 2 * κ) :=
            mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hL0 _)
        _ = L := by rw [mul_comm]; exact hqq
    have hRL : (R : ℝ) ≤ L := le_trans hR2 h2Lq
    -- bounds on J
    have hJ1 : L ^ κ ≤ (J : ℝ) + 1 := by rw [hJ]; exact (Nat.lt_floor_add_one _).le
    have hJpow : L ^ (κ * K0) ≤ ((J : ℝ) + 1) ^ K0 := by
      rw [Real.rpow_mul hL0, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hL0 _) hJ1 K0
    have hLK : 0 < L ^ (κ * K0) := Real.rpow_pos_of_pos hLpos _
    have hJpos : 0 < ((J : ℝ) + 1) ^ K0 := by positivity
    -- the product R (J+1)^(-K0)
    have hprod : (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L ^ (-2 * E0 - 1) := by
      calc (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L * (L ^ (κ * K0))⁻¹ :=
            mul_le_mul hRL (inv_anti₀ hLK hJpow) (inv_nonneg.mpr hJpos.le) hL0
        _ = L ^ (1 - κ * K0) := by
            rw [Real.rpow_sub hLpos, Real.rpow_one, div_eq_mul_inv]
        _ ≤ L ^ (-2 * E0 - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hprod1 : L ^ (-2 * E0 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hfpos : 0 < f := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hf
    refine ⟨by omega, by rw [Real.rpow_one]; exact hRL, le_trans hprod hprod1, ?_, ?_, ?_⟩
    · -- L^(4K0+1) ≤ f
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hf
    · -- the bracket of eq:main
      have hT1 : L ^ (θ - A0) ≤ L ^ (-E0 - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hT2 : Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ L ^ (-E0 - 1 / 2) := by
        calc Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ Real.sqrt (L ^ (-2 * E0 - 1)) :=
              Real.sqrt_le_sqrt hprod
          _ = L ^ (-E0 - 1 / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
              congr 1
              ring
      have hT3 : L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) ≤ L ^ (-E0 - 1 / 2) := by
        calc L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))
            ≤ L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * (L ^ Cflat) ^ (-(1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hf (by norm_num))
                (Real.rpow_nonneg hL0 _)
          _ = L ^ ((1 : ℝ) * K0 + 3 * A0 + 1 + Cflat * (-(1 / 20 : ℝ))) := by
              rw [← Real.rpow_mul hL0, ← Real.rpow_add hLpos]
          _ ≤ L ^ (-E0 - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hS0 : 0 ≤ L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
          L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) := by positivity
      have hsplit : L ^ (-E0 - 1 / 2) = L ^ (-E0) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 1
      have hE : 0 ≤ L ^ (-E0) := Real.rpow_nonneg hL0 _
      calc Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))
          ≤ |Cmain| * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hS0
        _ ≤ |Cmain| * (3 * L ^ (-E0 - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = L ^ (-E0) * (3 * |Cmain| * L ^ (-(1 / 2 : ℝ))) := by rw [hsplit]; ring
        _ ≤ L ^ (-E0) * 1 := mul_le_mul_of_nonneg_left hL3.le hE
        _ = L ^ (-E0) := mul_one _
    · -- exp(L)^(-1/4000) ≤ L^(-2 R E0)
      have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hlog : Real.log L ≤ (1 / (16000 * E0)) * L ^ (1 - (θ + 2 * κ)) := by
        have h := hL4
        rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hL0 _)] at h
        exact h
      rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.exp_le_exp]
      have hE0' : E0 ≠ 0 := hE0.ne'
      have key : Real.log L * (2 * (R : ℝ) * E0) ≤ L / 4000 := by
        calc Real.log L * (2 * (R : ℝ) * E0) ≤ Real.log L * (2 * (2 * L ^ (θ + 2 * κ)) * E0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) hE0.le) hlog0
          _ = 4 * E0 * L ^ (θ + 2 * κ) * Real.log L := by ring
          _ ≤ 4 * E0 * L ^ (θ + 2 * κ) * ((1 / (16000 * E0)) * L ^ (1 - (θ + 2 * κ))) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (L ^ (θ + 2 * κ) * L ^ (1 - (θ + 2 * κ))) / 4000 := by
              field_simp
              ring
          _ = L / 4000 := by rw [hqq]
      linarith [key]
  exact eventually_atTop.mp ev

end RootAProof
end


-- 原模块 RootDecompDefs479
section
/-! Shared definitions for the decomposition of EngineRoot.R, unit.
Imports only the inherited RootDefs chain. No new mathematical object is defined in
any statement file. RootSet, used only in ClassPartition, is inherited separately.
Path conventions retain n24/n43-n46; all pins below are conclusions, not assumptions.
-/

namespace RootDecomp479

open Reg Count Dirty Engine EngineRoot Matrix

/-- The integer points `z` with `|z_1|, |z_2| ≤ T` (the box used by `Zset`). -/
noncomputable def boxT (T : ℝ) : Finset Vec :=
  (Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)

/-- Canonical companion: `det z (wc z) = gcd(z_1, z_2)`, which is `1` for primitive `z`. -/
def wc (z : Vec) : Vec := (-(Int.gcdB z.1 z.2), Int.gcdA z.1 z.2)

/-- `ρ_j(r) = τ(w_j)/τ(z_j)`, `τ = tau (ν r)`, `w_j = wc z_j` (line 977). -/
noncomputable def rhoR (ν : ℤ) (r : ℝ) (z : Vec) : ℝ :=
  tau ((ν : ℝ) * r) (wc z) / tau ((ν : ℝ) * r) z

open Classical in
/-- The admissible vertices of a path: `z ∈ 𝒞`, `|z| ≤ T`, `G` a list (line 977). -/
noncomputable def nodeSet (X : Data) (ν : ℤ) (T : ℝ) : Finset (Vec × Finset (Site X)) :=
  ((boxT T).filter (Cnu ν)) ×ˢ (Finset.univ.filter (IsG (setup X)))

/-- Sequences `((z_j, G_j))_{0 ≤ j ≤ 2R}`. -/
abbrev PathV (X : Data) (R : ℕ) : Type := Fin (2 * R + 1) → Vec × Finset (Site X)

open Classical in
/-- Closed paths of length `2R` (line 979): `z_0 = e_1`, `(z_{2R}, G_{2R}) = (z_0, G_0)`, every vertex in
`nodeSet`, consecutive lists joined. -/
noncomputable def closedPaths (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) : Finset (PathV X R) :=
  (Fintype.piFinset (fun _ => nodeSet X ν T)).filter (fun p =>
    (p 0).1 = e1 ∧ p (Fin.last (2 * R)) = p 0 ∧
      ∀ j : Fin (2 * R), JoinedG X (p j.castSucc).2 (p j.succ).2)

/-- One step `(z, G) → (z', G')`: `∏_i (V_i (J+1))^{-1} Ψ(z, z'; D, a, b)` (line 977). -/
noncomputable def stepW (X : Data) (k : Kern) (z z' : Vec) (G G' : Finset (Site X)) : ℂ :=
  (edgeC X : ℂ) * Psi k z z' (DprodG X G G') (aprodG X G G') (bprodG X G G')

/-- `w(𝔭)` (line 977): even steps `𝒜(x_j, x_{j+1})`, odd steps `𝒜^*(x_j, x_{j+1}) = conj 𝒜(x_{j+1}, x_j)`. -/
noncomputable def pathW (X : Data) (k : Kern) (R : ℕ) (p : PathV X R) : ℂ :=
  ∏ j : Fin (2 * R),
    if (j : ℕ) % 2 = 0 then
      stepW X k (p j.castSucc).1 (p j.succ).1 (p j.castSucc).2 (p j.succ).2
    else
      star (stepW X k (p j.succ).1 (p j.castSucc).1 (p j.succ).2 (p j.castSucc).2)

/-- `S(𝔭)`, the sites of the lists of the path. -/
noncomputable def sitesOf (X : Data) (R : ℕ) (p : PathV X R) : Finset (Site X) :=
  Finset.univ.biUnion (fun j => (p j).2)

/-- Coherence (line 977), per site: the lines `[z_j]_q` with `q ∈ G_j` coincide. -/
def Coherent (X : Data) (R : ℕ) (p : PathV X R) : Prop :=
  ∀ (j j' : Fin (2 * R + 1)) (q : Site X), q ∈ (p j).2 → q ∈ (p j').2 →
    lineP (val q) (p j).1 = lineP (val q) (p j').1

/-- `Q ∈ 𝒲' = [A, 16A] × [B, 2B]`, for a real point. -/
def InW (A B : ℝ) (Q : ℝ × ℝ) : Prop := A ≤ Q.1 ∧ Q.1 ≤ 16 * A ∧ B ≤ Q.2 ∧ Q.2 ≤ 2 * B

/-- The conditions of `𝒱(𝔭)` at `q = (s, t_0, r)` (line 977): `g E z_j ∈ 𝒲'` and `(z_j, G_j)` good at
`ρ_j(r)`, for all `j`. -/
def Vcond (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) (q : ℝ × ℝ × ℝ) : Prop :=
  ∀ j : Fin (2 * R + 1),
    InW A B (gEr ν A B q.1 q.2.1 q.2.2 (p j).1) ∧
      Test1r X k (p j).2 (rhoR ν q.2.2 (p j).1) ∧ Test2r X (p j).2 (rhoR ν q.2.2 (p j).1)

/-- `𝒱(𝔭) ⊆ [1,16] × [1,2] × [0,1)` (line 977). -/
def Vset (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ rootBox ∧ Vcond X k ν A B R p q}

/-- The completion `c` of `Q = (u, v)` (line 904): for coprime `u ≥ 1`, `0 ≤ c < u` and
`u d - c v = 1` for some integer `d`. Junk elsewhere. -/
def cOf (Q : Vec) : ℤ := (-(Int.gcdB Q.1 Q.2)) % Q.1

/-- The prescribed lines (line 984, by lem:positions (iv)): `ℓ_q(g) = [z_j]_q` for every `q ∈ G_j`. -/
def LineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R) (Q : Vec) : Prop :=
  ∀ j : Fin (2 * R + 1), ∀ q ∈ (p j).2, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) (p j).1

open Classical in
/-- `N(𝔭)` (line 984): the coprime `(u, v)` with `(u/A, v/B, c/u) ∈ 𝒱(𝔭)` and the prescribed lines. -/
noncomputable def Ncount (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : ℕ :=
  ((boxPts A B).filter (fun Q =>
    Vcond X k ν A B R p ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∧
      LineCond X ν R p Q)).card

/-- The main term of `N(𝔭)` (line 996): `A B / ζ(2) · ∏_{q ∈ S(𝔭)} (q+1)^{-1} · vol 𝒱(𝔭)`. -/
noncomputable def mainN (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R) : ℝ :=
  A * B / (Real.pi ^ 2 / 6) * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
    (MeasureTheory.volume (Vset X k ν A B R p)).toReal

/-- Line 960 at size `T`: every sequence `z_0 = e_1, …, z_n` with `1 ≤ n ≤ 2R`, first coordinates
`(g E z_j)_1 ∈ [A, 16A]` at a real root, and a nonzero kernel factor on every step (in either
orientation, for the steps of `𝒜^*`) has `|z_j| ≤ T`. -/
def PathBoundAt (ν : ℤ) (k : Kern) (A B T : ℝ) (R : ℕ) : Prop :=
  ∀ (s t0 r : ℝ) (n : ℕ) (z : ℕ → Vec) (Dd a b : ℕ → ℕ),
    1 ≤ s → s ≤ 16 → 0 ≤ r → r < 1 → 1 ≤ n → n ≤ 2 * R → z 0 = e1 →
    (∀ j ≤ n, A ≤ (gEr ν A B s t0 r (z j)).1 ∧ (gEr ν A B s t0 r (z j)).1 ≤ 16 * A) →
    (∀ j < n, env k (z j) (z (j + 1)) (Dd j) (a j) (b j) ≠ 0 ∨
      env k (z (j + 1)) (z j) (Dd j) (a j) (b j) ≠ 0) →
    ∀ j ≤ n, |((z j).1 : ℝ)| ≤ T ∧ |((z j).2 : ℝ)| ≤ T

/-- The number of slabs `[k/M, (k+1)/M)` on which `1_{𝒱(𝔭)}` can fail to be a product set (line 994):
`(2R+1)` positions, multipliers `|n| ≤ Nmax`, `K+1` thresholds, `≤ 2(256|ν||n|+1)` breakpoints each,
plus `4` slabs at the ends of the interval `{r : τ_j(r) ∈ [1/16, 16] ∀ j}`. -/
def nbBound (ν : ℤ) (K R Nmax : ℕ) : ℕ :=
  (2 * R + 1) * ((2 * Nmax + 1) * (K + 1) * (2 * (256 * ν.natAbs * Nmax + 1))) + 4

/-- The per-path error of the slab count (lines 994-996), divided by `A B`, for `M` slabs, `S ≤ Smax`,
`|z_{j,2}| ≤ Z2` and at most `NB` boundary slabs; `C0` is the constant of the class count. -/
noncomputable def slabErr (C0 A B Smax Z2 : ℝ) (M NB : ℕ) (ν : ℤ) : ℝ :=
  2 * M * C0 * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) +
    4 * (4096 * |(ν : ℝ)| * Z2 / M) +
    60 * (512 * |(ν : ℝ)| * Z2 / M + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
    16 * (4096 * |(ν : ℝ)| * Z2 / M) * (512 * |(ν : ℝ)| * Z2 / M + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
    15 * NB / M

/-- The explicit absolute path mass bound (U3): `C_*^2 (#box · #lists)^{2R+1} (edge · 2 η_m^2 ψ_m)^{2R}`
with `V_i ≥ v0`, at most `K·Pmax` sites, `T` the size of the box. -/
noncomputable def massExpl (K J R : ℕ) (v0 Pmax T ηm ψm : ℝ) : ℝ :=
  (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K *
    ((2 * T + 1) ^ 2 * (K * Pmax) ^ (K * (J + 1))) ^ (2 * R + 1) *
      (v0⁻¹ ^ K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)

/-- The actual primes appearing on a path; distinct from sites when bands overlap. -/
noncomputable def primesOf (X : Data) (R : ℕ) (p : PathV X R) : Finset ℕ :=
  (sitesOf X R p).image val

/-- A common line chosen at an occurrence. Under coherence and injectivity of site values
this equals the line at every occurrence of the prime. Junk at primes not used. -/
noncomputable def lambdaOf (X : Data) (R : ℕ) (p : PathV X R) (q : ℕ) : Option (ZMod q) := by
  classical
  exact if h : ∃ j : Fin (2 * R + 1), ∃ t ∈ (p j).2, val t = q then
    lineP q (p (Classical.choose h)).1 else none

/-- Squarefree modulus once every member of Sp is prime. Empty product is one. -/
def modulus (Sp : Finset ℕ) : ℕ := ∏ p ∈ Sp, p

/-- The prescribed-line residue classes g0 mod S. The integer representatives reduce
correctly mod every p in Sp since p divides S. Defined as a set to avoid a fictitious
Fintype for SL2(ZMod 0) when Sp contains zero outside the hypotheses. -/
def classes (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)) :
    Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :=
  {g0 | ∀ p ∈ Sp, ellP p ν (g0 0 0).val (g0 0 1).val = lam p}

/-- Box count with prescribed lines, before imposing the path-specific V(p). -/
noncomputable def lineCount (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ) : ℕ := by
  classical
  exact ((boxPts A B).filter (fun Q => (Q.1 : ℝ) / A ∈ I1 ∧ (Q.2 : ℝ) / B ∈ I2 ∧
    (cOf Q : ℝ) / Q.1 ∈ I3 ∧ ∀ p ∈ Sp, ellP p ν Q.1 (cOf Q) = lam p)).card

open Classical in
/-- Closed finite and boundary conclusions for every new definition. -/
def DefsPins : Prop :=
  -- boxT, wc, rhoR, including the singular denominator and negative cutoff.
  (boxT 1).card = 9 ∧ boxT (1 / 2) = {(0, 0)} ∧ boxT (-1) = ∅ ∧
  wc e1 = (0, 1) ∧ wc (-3, 5) = (1, -2) ∧ det (2, 3) (wc (2, 3)) = 1 ∧
  (∀ (ν : ℤ) (r : ℝ), rhoR ν r e1 = -((ν : ℝ) * r)) ∧
  rhoR 1 1 (1, 1) = 0 ∧
  -- nodeSet and PathV, at a cutoff too small for any primitive point and at R=0.
  (∀ (X : Data) (ν : ℤ), nodeSet X ν 0 = ∅) ∧
  (∀ X : Data, PathV X 0 = (Fin 1 → Vec × Finset (Site X))) ∧
  (∀ (X : Data) (ν : ℤ) (R : ℕ), closedPaths X ν 0 R = ∅) ∧
  (∀ (X : Data) (ν : ℤ) (G : Finset (Site X)), IsG (setup X) G →
    (fun _ => (e1, G) : PathV X 0) ∈ closedPaths X ν 1 0) ∧
  -- stepW at the empty omission window; pathW at R=0 and the first adjoint.
  (∀ (X : Data) (k : Kern), stepW X {k with d0 := 0} e1 e1 ∅ ∅ = 0) ∧
  (∀ (X : Data) (k : Kern) (p : PathV X 0), pathW X k 0 p = 1) ∧
  (∀ (X : Data) (k : Kern) (p : PathV X 1),
    pathW X k 1 p = stepW X k (p 0).1 (p 1).1 (p 0).2 (p 1).2 *
      star (stepW X k (p 2).1 (p 1).1 (p 2).2 (p 1).2)) ∧
  -- sitesOf, Coherent and InW; the empty list is allowed in the definitions.
  (∀ X : Data, sitesOf X 0 (fun _ => (e1, ∅)) = ∅) ∧
  (∀ X : Data, Coherent X 0 (fun _ => (e1, ∅))) ∧
  InW 1 1 (1, 1) ∧ InW 1 1 (16, 2) ∧ ¬ InW 1 1 (17, 2) ∧
  InW 0 0 (0, 0) ∧
  -- Vcond and Vset at a single e1, with vacuous tests and a nonempty box.
  (∀ (X : Data) (k : Kern),
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) (1, 1, 0)) ∧
  (∀ (X : Data) (k : Kern),
    Vset X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = rootBox) ∧
  -- Canonical c uses Euclidean remainder; its junk at u=0 is recorded exactly.
  cOf (3, 2) = 1 ∧ cOf (5, 3) = 3 ∧ cOf (1, 7) = 0 ∧ cOf (0, 0) = -1 ∧
  (∀ Q : Vec, 1 ≤ Q.1 → Primitive Q →
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ ∃ d : ℤ, Q.1 * d - cOf Q * Q.2 = 1) ∧
  (∀ (X : Data) (ν : ℤ) (Q : Vec), LineCond X ν 0 (fun _ => (e1, ∅)) Q) ∧
  -- Ncount and mainN at the same single-root path; boxPts(1,1) has 24 points.
  (∀ (X : Data) (k : Kern),
    Ncount X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 24) ∧
  (∀ (X : Data) (k : Kern),
    mainN X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 90 / Real.pi ^ 2) ∧
  -- PathBoundAt deliberately has no positive n when R=0.
  (∀ (ν : ℤ) (k : Kern) (A B T : ℝ), PathBoundAt ν k A B T 0) ∧
  nbBound 0 0 0 0 = 6 ∧ nbBound 1 1 1 1 = 9256 ∧
  slabErr 0 1 1 1 0 1 0 0 = 0 ∧ slabErr 0 1 1 1 0 1 1 1 = 15 ∧
  slabErr 0 1 1 1 1 0 0 1 = 960 ∧
  massExpl 0 0 0 1 1 0 1 1 = 1 ∧ massExpl 1 0 1 1 1 1 1 1 = 2916 ∧
  -- Actual primes, the unused-prime convention, modulus, classes and lineCount.
  (∀ X : Data, primesOf X 0 (fun _ => (e1, ∅)) = ∅) ∧
  (∀ (X : Data) (q : ℕ), lambdaOf X 0 (fun _ => (e1, ∅)) q = none) ∧
  modulus ∅ = 1 ∧ modulus {2, 3} = 6 ∧ modulus {2, 3, 5} = 30 ∧
  (∀ (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)), classes ∅ ν lam = Set.univ) ∧
  Nat.card (classes {2} 1 (fun _ => none)) = 2 ∧
  lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = 1 ∧
  lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) ∅ = 0 ∧
  -- Totalized operations used in the bounds, pinned at forbidden endpoints too.
  (7 : ℤ) / 0 = 0 ∧ (-7 : ℤ) / 2 = -4 ∧ (3 : ℝ) / 0 = 0 ∧
  (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 ∧ (0 : ℝ) ^ (0 : ℝ) = 1 ∧
  (⌊(-1 : ℝ)⌋ : ℤ) = -1 ∧ (⌊(-1 : ℝ)⌋₊ : ℕ) = 0 ∧
  (⌈(-1 : ℝ)⌉₊ : ℕ) = 0 ∧ (⌈(3/2 : ℝ)⌉₊ : ℕ) = 2

end RootDecomp479
end


-- 原模块 RootAltPath479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen AltPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def AltPath : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (R : ℕ) (x y : ι),
    ((M * Mᴴ) ^ R) x y =
      ∑ f ∈ (Finset.univ : Finset (Fin (2 * R + 1) → ι)).filter
          (fun f => f 0 = x ∧ f (Fin.last (2 * R)) = y),
        ∏ j : Fin (2 * R),
          if (j : ℕ) % 2 = 0 then M (f j.castSucc) (f j.succ) else star (M (f j.succ) (f j.castSucc))

end RootDecomp479
end


-- 原模块 AltPathProof484
section
namespace ModelPath484
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def chain (a : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | n + 1 => a 0 * chain (fun j => a (j + 1)) n

noncomputable def wt (a : ℕ → Matrix ι ι ℂ) (n : ℕ) (p : Fin (n+1) → ι) : ℂ :=
  ∏ j : Fin n, a j (p j.castSucc) (p j.succ)

lemma sum_cons (n : ℕ) (H : (Fin (n+1) → ι) → ℂ) :
    ∑ p, H p = ∑ x : ι, ∑ q : Fin n → ι, H (Fin.cons x q) := by
  exact ((Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ι))
    (fun u => H (Fin.cons u.1 u.2)) H (fun _ => rfl)).symm).trans (Fintype.sum_prod_type _)

lemma wt_cons (a : ℕ → Matrix ι ι ℂ) (n : ℕ) (x : ι) (p : Fin (n+1) → ι) :
    wt a (n+1) (Fin.cons x p) = a 0 x (p 0) * wt (fun j => a (j+1)) n p := by
  simp [wt, Fin.prod_univ_succ]

lemma chain_paths (n : ℕ) (a : ℕ → Matrix ι ι ℂ) (x y : ι) :
    chain a n x y = ∑ p : Fin (n+1) → ι,
      if p 0 = x ∧ p (Fin.last n) = y then wt a n p else 0 := by
  induction n generalizing a x y with
  | zero =>
    rw [sum_cons]
    by_cases h : x = y
    · subst y
      simp [chain, wt, Matrix.one_apply]
    · have h' : ∀ u : ι, ¬ (u = x ∧ u = y) := by
        intro u hu
        exact h (hu.1.symm.trans hu.2)
      simp [chain, wt, Matrix.one_apply, h, h']
  | succ n ih =>
    rw [chain, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [sum_cons]
    simp only [Fin.cons_zero, Fin.cons_last, wt_cons]
    simp_rw [ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel]
    simp

lemma chain_alt (R : ℕ) (M N : Matrix ι ι ℂ) :
    chain (fun j => if j % 2 = 0 then M else N) (2 * R) = (M * N) ^ R := by
  induction R with
  | zero => simp [chain]
  | succ R ih =>
    rw [show 2 * (R + 1) = (2 * R + 1) + 1 by omega]
    simp only [chain, Nat.zero_mod, ite_true, Nat.zero_add]
    simp only [Nat.reduceMod, Nat.reduceEqDiff, ite_false]
    have h : (fun j : ℕ => if (j + 1 + 1) % 2 = 0 then M else N) =
        (fun j : ℕ => if j % 2 = 0 then M else N) := by
      funext j
      have hm : (j+1+1)%2 = j%2 := by omega
      rw [hm]
    rw [h, ih, pow_succ']
    exact (Matrix.mul_assoc _ _ _).symm

theorem altPath : RootDecomp479.AltPath := by
  intro ι _ _ M R x y
  rw [← chain_alt R M Mᴴ, chain_paths, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with h
  · unfold wt
    apply Finset.prod_congr rfl
    intro j hj
    split_ifs <;> simp_all [Matrix.conjTranspose_apply]
  · rfl

end ModelPath484
end


-- 原模块 RootPathBound479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen PathBound; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathBound : Prop :=
  ∀ (ν : ℤ) (T0 Cpos : ℝ) (k : Kern) (A B : ℝ) (R : ℕ),
    (∀ x, T0 < |x| → k.ψ1 x = 0) → 32 + 1024 * (|(ν : ℝ)| + 1) * max T0 0 ≤ Cpos →
    1 ≤ k.Y → 0 < A → 1 ≤ R →
    PathBoundAt ν k A B (Cpos * R * k.d0 * k.Y) R

end RootDecomp479
end


-- 原模块 PathSupport483
section
namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- All guards and the support factor of a nonzero envelope. -/
theorem env_support (k : Kern) (z w : Vec) (D a b : ℕ)
    (h : env k z w D a b ≠ 0) :
    D ≠ 0 ∧ k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0 ∧
      (D : ℤ) ∣ det z w ∧ k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
  have hD : D ≠ 0 := by
    intro he
    subst D
    simp [env] at h
  have hdvd : (D : ℤ) ∣ det z w := by
    by_contra hn
    simp [env, hn] at h
  have hwin : k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0 := by
    by_contra hn
    simp [env, hdvd, hn] at h
  have hpsi : k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
    intro he
    simp only [env, ite_eq_left hdvd, he, mul_zero, ne_eq, not_true_eq_false] at h
  exact ⟨hD, hwin.1, hwin.2, hdvd, hpsi⟩

/-- Support bounds including the scale forced by the first edge. -/
theorem env_det_bound (k : Kern) (T0 : ℝ) (z w : Vec) (D a b : ℕ)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y)
    (h : env k z w D a b ≠ 0) :
    (1 / 2 : ℝ) < k.d0 ∧
      |(det z w : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
  obtain ⟨hD, hwinlo, hwinhi, hdvd, hpsi⟩ := env_support k z w D a b h
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
  have hd0 : (1 / 2 : ℝ) < k.d0 := by linarith
  refine ⟨hd0, ?_⟩
  have hYpos : 0 < k.Y := by linarith
  have hq : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ T0 := by
    by_contra hn
    exact hpsi (hsupp _ (lt_of_not_ge hn))
  have hq' : |((det z w / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
    rw [abs_div, abs_of_pos hYpos] at hq
    exact (div_le_iff₀ hYpos).mp (hq.trans (le_max_left _ _))
  have hid : (det z w : ℝ) = (D : ℝ) * ((det z w / D : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
  calc
    (D : ℝ) * |((det z w / D : ℤ) : ℝ)| ≤ D * (max T0 0 * k.Y) :=
      mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg D)
    _ ≤ (2 * k.d0) * (max T0 0 * k.Y) :=
      mul_le_mul_of_nonneg_right hwinhi.le (mul_nonneg (le_max_right _ _) hYpos.le)
    _ = 2 * k.d0 * k.Y * max T0 0 := by ring

/-- The reversed envelope requires no symmetry assumption on psi. -/
theorem edge_det_bound (k : Kern) (T0 : ℝ) (z w : Vec) (D a b : ℕ)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y)
    (h : env k z w D a b ≠ 0 ∨ env k w z D a b ≠ 0) :
    (1 / 2 : ℝ) < k.d0 ∧
      |(det z w : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
  rcases h with h | h
  · exact env_det_bound k T0 z w D a b hsupp hY h
  · obtain ⟨hd, hb⟩ := env_det_bound k T0 w z D a b hsupp hY h
    refine ⟨hd, ?_⟩
    have he : det z w = -det w z := by unfold det; ring
    simpa only [he, Int.cast_neg, abs_neg] using hb

end PathProof483
end


-- 原模块 PathGeometry483
section
namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- Use the scaled strip [1,16] to avoid losses from bounding s twice. -/
theorem scaled_strip (ν : ℤ) (A B s t r : ℝ) (z : Vec) (hA : 0 < A)
    (h : A ≤ (gEr ν A B s t r z).1 ∧ (gEr ν A B s t r z).1 ≤ 16 * A) :
    1 ≤ s * tau ((ν : ℝ) * r) z ∧ s * tau ((ν : ℝ) * r) z ≤ 16 := by
  change A ≤ A * s * tau ((ν : ℝ) * r) z ∧
    A * s * tau ((ν : ℝ) * r) z ≤ 16 * A at h
  constructor <;> nlinarith [h.1, h.2]

/-- Exact slope identity, including both signs of the determinant. -/
theorem slope_identity (ρ s : ℝ) (z w : Vec)
    (hz : s * tau ρ z ≠ 0) (hw : s * tau ρ w ≠ 0) :
    (w.2 : ℝ) / (s * tau ρ w) - (z.2 : ℝ) / (s * tau ρ z) =
      s * (det z w : ℝ) / ((s * tau ρ z) * (s * tau ρ w)) := by
  have hs0 : s ≠ 0 := (mul_ne_zero_iff.mp hz).1
  have htz : tau ρ z ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have htw : tau ρ w ≠ 0 := (mul_ne_zero_iff.mp hw).2
  field_simp [hs0, htz, htw]
  unfold tau det
  push_cast
  ring

/-- A single slope increment is bounded in the scaled strip. -/
theorem slope_increment (ρ s L : ℝ) (z w : Vec) (hs : 0 ≤ s)
    (hz : 1 ≤ s * tau ρ z) (hw : 1 ≤ s * tau ρ w)
    (hd : |(det z w : ℝ)| ≤ L) :
    |(w.2 : ℝ) / (s * tau ρ w) - (z.2 : ℝ) / (s * tau ρ z)| ≤ s * L := by
  have hpz : 0 < s * tau ρ z := by linarith
  have hpw : 0 < s * tau ρ w := by linarith
  have hden : 1 ≤ (s * tau ρ z) * (s * tau ρ w) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]
  rw [slope_identity ρ s z w (ne_of_gt hpz) (ne_of_gt hpw), abs_div,
    abs_mul s, abs_of_nonneg hs, abs_of_pos (mul_pos hpz hpw)]
  have hnum : 0 ≤ s * |(det z w : ℝ)| := mul_nonneg hs (abs_nonneg _)
  calc
    s * |(det z w : ℝ)| / ((s * tau ρ z) * (s * tau ρ w)) ≤
        s * |(det z w : ℝ)| := div_le_self hnum hden
    _ ≤ s * L := mul_le_mul_of_nonneg_left hd hs

/-- Finite summation by induction, starting at a zero slope. -/
theorem slope_sum (f : ℕ → ℝ) (H : ℝ) (n : ℕ) (h0 : f 0 = 0)
    (hd : ∀ j < n, |f (j + 1) - f j| ≤ H) :
    ∀ j ≤ n, |f j| ≤ (j : ℝ) * H := by
  intro j hj
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have hjn : j < n := by omega
    have hprev := ih (by omega)
    calc
      |f (j + 1)| = |(f (j + 1) - f j) + f j| := by congr 1; ring
      _ ≤ |f (j + 1) - f j| + |f j| := abs_add_le _ _
      _ ≤ H + (j : ℝ) * H := add_le_add (hd j hjn) hprev
      _ = ((j + 1 : ℕ) : ℝ) * H := by push_cast; ring

end PathProof483

namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- The coordinate bound at every vertex, for an arbitrary real determinant bound. -/
theorem vertical_bound (ρ s L : ℝ) (n R : ℕ) (z : ℕ → Vec)
    (hs : 1 ≤ s) (hs16 : s ≤ 16) (hL : 0 ≤ L) (hn : n ≤ 2 * R)
    (h0 : z 0 = e1)
    (ht : ∀ j ≤ n, 1 ≤ s * tau ρ (z j) ∧ s * tau ρ (z j) ≤ 16)
    (hd : ∀ j < n, |(det (z j) (z (j + 1)) : ℝ)| ≤ L) :
    ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 512 * (R : ℝ) * L := by
  have hs0 : 0 ≤ s := by linarith
  have hf0 : ((z 0).2 : ℝ) / (s * tau ρ (z 0)) = 0 := by simp [h0, e1]
  have hf := slope_sum (fun j => ((z j).2 : ℝ) / (s * tau ρ (z j)))
    (s * L) n hf0 (by
      intro j hj
      exact slope_increment ρ s L (z j) (z (j + 1)) hs0
        (ht j (by omega)).1 (ht (j + 1) (by omega)).1 (hd j hj))
  intro j hj
  have htpos : 0 < s * tau ρ (z j) := lt_of_lt_of_le zero_lt_one (ht j hj).1
  have hcast : (j : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hj.trans hn
  have hsL : s * L ≤ 16 * L := mul_le_mul_of_nonneg_right hs16 hL
  calc
    |((z j).2 : ℝ)| = |((z j).2 : ℝ) / (s * tau ρ (z j))| * (s * tau ρ (z j)) := by
      rw [abs_div, abs_of_pos htpos, div_mul_cancel₀ _ (ne_of_gt htpos)]
    _ ≤ ((j : ℝ) * (s * L)) * 16 :=
      mul_le_mul (hf j hj) (ht j hj).2 htpos.le
        (mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hs0 hL))
    _ ≤ ((2 * (R : ℝ)) * (16 * L)) * 16 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact mul_le_mul hcast hsL (mul_nonneg hs0 hL) (by positivity)
    _ = 512 * (R : ℝ) * L := by ring

end PathProof483
end


-- 原模块 PathBoundProof483
section
namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- Unconditional proof of the frozen PathBound, including empty-scale cases. -/
theorem pathBound : RootDecomp479.PathBound := by
  intro ν T0 Cpos k A B R hsupp hC hY hA hR
  intro s t0 r n z D a b hs hs16 hr hr1 hn hnR hz0 hbox hedge
  have hdets : ∀ j < n, (1 / 2 : ℝ) < k.d0 ∧
      |(det (z j) (z (j + 1)) : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
    intro j hj
    exact edge_det_bound k T0 (z j) (z (j + 1)) (D j) (a j) (b j)
      hsupp hY (hedge j hj)
  have hd0 : (1 / 2 : ℝ) < k.d0 := (hdets 0 (by omega)).1
  have hdpos : 0 < k.d0 := by linarith
  have hYpos : 0 < k.Y := by linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hspos : 0 < s := by linarith
  have hM : 0 ≤ max T0 0 := le_max_right _ _
  have ht : ∀ j ≤ n, 1 ≤ s * tau ((ν : ℝ) * r) (z j) ∧
      s * tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    intro j hj
    exact scaled_strip ν A B s t0 r (z j) hA (hbox j hj)
  have hy : ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 1024 * (R : ℝ) * k.d0 * k.Y * max T0 0 := by
    intro j hj
    have h := vertical_bound ((ν : ℝ) * r) s (2 * k.d0 * k.Y * max T0 0)
      n R z hs hs16 (by positivity) hnR hz0 ht (fun i hi => (hdets i hi).2) j hj
    convert h using 1 <;> ring
  have hbase : (1 / 2 : ℝ) ≤ (R : ℝ) * k.d0 * k.Y := by
    have h1 : k.d0 ≤ (R : ℝ) * k.d0 := by nlinarith
    have h2 : (R : ℝ) * k.d0 ≤ (R : ℝ) * k.d0 * k.Y := by
      exact le_mul_of_one_le_right (by positivity) hY
    exact hd0.le.trans (h1.trans h2)
  have hscale : 0 ≤ (R : ℝ) * k.d0 * k.Y := by positivity
  have hcut := mul_le_mul_of_nonneg_right hC hscale
  have hcut' : 32 * ((R : ℝ) * k.d0 * k.Y) +
      (|(ν : ℝ)| + 1) * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) ≤
      Cpos * R * k.d0 * k.Y := by nlinarith [hcut]
  have hvert0 : 0 ≤ 1024 * (R : ℝ) * k.d0 * k.Y * max T0 0 := by positivity
  intro j hj
  have htpos : 0 < tau ((ν : ℝ) * r) (z j) := by
    have hp : 0 < s * tau ((ν : ℝ) * r) (z j) := lt_of_lt_of_le zero_lt_one (ht j hj).1
    exact (mul_pos_iff_of_pos_left hspos).mp hp
  have ht16 : tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    nlinarith [(ht j hj).2, mul_nonneg (sub_nonneg.mpr hs) htpos.le]
  have hxid : ((z j).1 : ℝ) = tau ((ν : ℝ) * r) (z j) +
      (ν : ℝ) * r * ((z j).2 : ℝ) := by unfold tau; ring
  have hx : |((z j).1 : ℝ)| ≤ 16 + |(ν : ℝ)| *
      (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) := by
    calc
      |((z j).1 : ℝ)| = |tau ((ν : ℝ) * r) (z j) + (ν : ℝ) * r * ((z j).2 : ℝ)| := congrArg abs hxid
      _ ≤ |tau ((ν : ℝ) * r) (z j)| + |(ν : ℝ) * r * ((z j).2 : ℝ)| := abs_add_le _ _
      _ = tau ((ν : ℝ) * r) (z j) + |(ν : ℝ)| * r * |((z j).2 : ℝ)| := by
        rw [abs_of_pos htpos, abs_mul, abs_mul, abs_of_nonneg hr]
      _ ≤ 16 + |(ν : ℝ)| * |((z j).2 : ℝ)| := by
        have hnr : |(ν : ℝ)| * r ≤ |(ν : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) hr1.le
        exact add_le_add ht16 (mul_le_mul_of_nonneg_right hnr (abs_nonneg _))
      _ ≤ 16 + |(ν : ℝ)| * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy j hj) (abs_nonneg _))
  constructor
  · nlinarith [abs_nonneg (ν : ℝ)]
  · have hprod : 0 ≤ |(ν : ℝ)| * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) :=
      mul_nonneg (abs_nonneg _) hvert0
    nlinarith [hy j hj]

end PathProof483
end


-- 原模块 RootModelPath479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ModelPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ModelPath : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r))
    (W : CompanionChoice Z) (R : ℕ) (G : Finset (Site X)),
    1 ≤ R → Z.points = Zset ν A B T s t0 r →
    momentG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
        (AAAof (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
          (Good ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)
          (kPsi ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)) R G =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p),
          pathW X k R p * (if Vcond X k ν A B R p (s, t0, r) then (1 : ℂ) else 0) *
            ∏ q ∈ sitesOf X R p, (((val q : ℕ) : ℂ) + 1)⁻¹

end RootDecomp479
end


-- 原模块 LineAverage484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix
set_option maxHeartbeats 1000000

noncomputable def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

variable (D : Setup) {κ : Type} [Fintype κ]

noncomputable def used (G : κ → Finset D.S) : Finset D.S :=
  Finset.univ.biUnion G

def coherent (G : κ → Finset D.S) (z : κ → D.Pos) : Prop :=
  ∀ i j q, q ∈ G i → q ∈ G j → D.line (z i) q = D.line (z j) q

def pinned (G : κ → Finset D.S) (z : κ → D.Pos) (ω : Omega D) : Prop :=
  ∀ i q, q ∈ G i → ω q = D.line (z i) q

lemma indicator_forall (ω : Omega D) (b : (q : D.S) → D.L q → Prop) :
    ind (∀ q, b q (ω q)) = ∏ q : D.S, ind (b q (ω q)) := by
  by_cases h : ∀ q, b q (ω q)
  · simp [h]
  · rw [ind_neg h]
    push_neg at h
    obtain ⟨q, hq⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ind_neg hq)

lemma pinned_coherent (G : κ → Finset D.S) (z : κ → D.Pos) (ω : Omega D)
    (h : pinned D G z ω) : coherent D G z := by
  intro i j q hi hj
  exact (h i q hi).symm.trans (h j q hj)

lemma line_average (G : κ → Finset D.S) (z : κ → D.Pos) :
    (Fintype.card (Omega D) : ℂ)⁻¹ * (∑ ω : Omega D, ind (pinned D G z ω)) =
      ind (coherent D G z) * ∏ q ∈ used D G, (n D q : ℂ)⁻¹ := by
  by_cases hc : coherent D G z
  · rw [ind_pos hc, one_mul]
    have hsum : (∑ ω : Omega D, ind (pinned D G z ω)) =
        ∏ q : D.S, if q ∈ used D G then (1 : ℂ) else n D q := by
      calc
        _ = ∑ ω : Omega D, ∏ q : D.S,
            ind (∀ i, q ∈ G i → ω q = D.line (z i) q) := by
          apply Finset.sum_congr rfl
          intro ω hω
          have he : pinned D G z ω = (∀ q, ∀ i, q ∈ G i → ω q = D.line (z i) q) :=
            propext forall_comm
          rw [he]
          exact indicator_forall D ω (fun q v => ∀ i, q ∈ G i → v = D.line (z i) q)
        _ = ∏ q : D.S, ∑ v : D.L q,
            ind (∀ i, q ∈ G i → v = D.line (z i) q) :=
          (Fintype.prod_sum (fun (q : D.S) (v : D.L q) =>
            ind (∀ i, q ∈ G i → v = D.line (z i) q))).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro q hq
          by_cases hused : q ∈ used D G
          · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hused
            have hv : ∀ v : D.L q, (∀ j, q ∈ G j → v = D.line (z j) q) ↔
                v = D.line (z i) q := by
              intro v
              constructor
              · intro h; exact h i hqi
              · intro h j hj; exact h.trans (hc i j q hqi hj)
            simp [ind, hv, hused]
          · have hnone : ∀ i, q ∉ G i := by
              intro i hi
              exact hused (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
            simp [ind, hnone, hused, n]
    rw [hsum]
    have hcard : (Fintype.card (Omega D) : ℂ) = ∏ q : D.S, (n D q : ℂ) := by
      simp [Omega, n, Nat.cast_prod]
    rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ q : D.S, if q ∈ used D G then (n D q : ℂ)⁻¹ else 1 := by
        apply Finset.prod_congr rfl
        intro q hq
        have hn : (n D q : ℂ) ≠ 0 := by
          exact_mod_cast (Fintype.card_ne_zero (α := D.L q))
        by_cases h : q ∈ used D G <;> simp [h, hn]
      _ = _ := by simp
  · have hp : ∀ ω : Omega D, ¬ pinned D G z ω := by
      intro ω hω
      exact hc (pinned_coherent D G z ω hω)
    simp [hp, hc]

end ModelPath484
end


-- 原模块 ProjectedPaths484
section
namespace ModelPath484
open Classical
open Reg Count Dirty Engine Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def altWt (M : Matrix ι ι ℂ) (n : ℕ) (p : Fin (n+1) → ι) : ℂ :=
  ∏ j : Fin n, if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
    else star (M (p j.succ) (p j.castSucc))

open Classical in
noncomputable def gate (M : Matrix ι ι ℂ) (b : ι → Prop) : Matrix ι ι ℂ :=
  fun x y => if b x ∧ b y then M x y else 0

lemma altWt_gate (M : Matrix ι ι ℂ) (b : ι → Prop) (n : ℕ) (hn : 1 ≤ n)
    (p : Fin (n+1) → ι) :
    altWt (gate M b) n p = if ∀ j, b (p j) then altWt M n p else 0 := by
  have hf (j : Fin n) :
      (if (j : ℕ) % 2 = 0 then gate M b (p j.castSucc) (p j.succ)
        else star (gate M b (p j.succ) (p j.castSucc))) =
      if b (p j.castSucc) ∧ b (p j.succ) then
        (if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
          else star (M (p j.succ) (p j.castSucc))) else 0 := by
    by_cases he : (j : ℕ) % 2 = 0 <;>
      by_cases hl : b (p j.castSucc) <;> by_cases hr : b (p j.succ) <;>
        simp [gate, he, hl, hr]
  unfold altWt
  simp_rw [hf]
  by_cases hb : ∀ j, b (p j)
  · simp [hb]
  · rw [ite_eq_right hb]
    push_neg at hb
    obtain ⟨j, hj⟩ := hb
    by_cases hjn : (j : ℕ) < n
    · let e : Fin n := ⟨j, hjn⟩
      have he : e.castSucc = j := Fin.ext rfl
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he, hj]
    · let e : Fin n := ⟨n-1, by omega⟩
      have he : e.succ = j := by apply Fin.ext; dsimp [e]; omega
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he, hj]

variable (D : Setup)

def pin (ω : Omega D) (s : State D) : Prop :=
  ∀ q ∈ grp s, ω q = D.line (pos s) q

lemma Aom_gate (M : Matrix (State D) (State D) ℂ) (ω : Omega D) :
    Aom D M ω = gate M (pin D ω) := by
  ext s t
  simp only [Aom, PiOm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [gate, pin]
  split_ifs <;> simp_all
  all_goals
    symm
    apply ite_eq_right
    aesop

lemma uomG_apply (ω : Omega D) (G : Finset D.S) (s : State D) :
    uomG D ω G s =
      if pos s = D.root ∧ grp s = G ∧ pin D ω s then (C D : ℂ) else 0 := by
  unfold uomG
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp only [pin]
    by_cases hs : pos s = D.root ∧ grp s = G <;>
      by_cases hp : ∀ q ∈ grp s, ω q = D.line (pos s) q <;>
        simp [← and_assoc, hs, hp, Matrix.mulVec_single_one, PiOm, Matrix.diagonal_apply,
          Pi.smul_apply, smul_eq_mul]

  · intro t ht hts
    by_cases ht' : pos t = D.root ∧ grp t = G <;>
      simp [ht', Matrix.mulVec_single_one, PiOm, Matrix.diagonal_apply,
        Pi.smul_apply, smul_eq_mul, hts, Ne.symm hts]
  · simp

lemma uomG_root (ω : Omega D) (x : State D) (hx : pos x = D.root) :
    uomG D ω (grp x) = Pi.single x (if pin D ω x then (C D : ℂ) else 0) := by
  funext s
  rw [uomG_apply]
  have he : (pos s = D.root ∧ grp s = grp x) ↔ s = x := by
    constructor
    · rintro ⟨hpos, hgrp⟩
      apply Subtype.ext
      exact Prod.ext (hpos.trans hx.symm) hgrp
    · rintro rfl; exact ⟨hx, rfl⟩
  simp only [← and_assoc, he]
  by_cases h : s = x <;> simp [h, Pi.single_apply]

lemma quad_single (M : Matrix ι ι ℂ) (x : ι) (c : ℂ) :
    star (Pi.single x c) ⬝ᵥ (M *ᵥ Pi.single x c) = star c * M x x * c := by
  simp only [dotProduct, Matrix.mulVec_single]
  rw [Finset.sum_eq_single x]
  · simp [Pi.single_apply, mul_assoc]
  · intro y hy hyx
    simp [Pi.single_apply, hyx, Ne.symm hyx]
  · simp

end ModelPath484
end


-- 原模块 StateMoment484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix RootDecomp479

variable (D : Setup)

noncomputable def statePaths (R : ℕ) (x : State D) : Finset (Fin (2*R+1) → State D) :=
  Finset.univ.filter (fun p => p 0 = x ∧ p (Fin.last (2*R)) = x)

lemma projected_paths (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) :
    ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x =
    ∑ p ∈ statePaths D R x,
      if pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω then
        altWt M (2*R) p else 0 := by
  rw [hAlt]
  unfold statePaths
  apply Finset.sum_congr rfl
  intro p hp
  change altWt (Aom D M ω) (2*R) p = _
  rw [Aom_gate, altWt_gate M (pin D ω) (2*R) (by omega)]
  exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)

lemma projected_zero (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : ¬ pin D ω x) :
    ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x = 0 := by
  rw [projected_paths D hAlt M ω R hR x]
  apply Finset.sum_eq_zero
  intro p hp
  have hp0 := (Finset.mem_filter.mp hp).2.1
  have hpin : ¬ pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω := by
    intro h
    apply hx
    simpa [pin, hp0] using h 0
  simp [hpin]

lemma start_quadratic (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (ω : Omega D) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    star (uomG D ω (grp x)) ⬝ᵥ
      (((Aom D M ω * (Aom D M ω)ᴴ)^R) *ᵥ uomG D ω (grp x)) =
      ((C D ^ 2 : ℝ) : ℂ) * ((Aom D M ω * (Aom D M ω)ᴴ)^R) x x := by
  rw [uomG_root D ω x hx, quad_single]
  by_cases hp : pin D ω x
  · simp [hp, pow_two, mul_comm, mul_left_comm, mul_assoc]
  · simp [hp, projected_zero D hAlt M ω R hR x hp]

lemma moment_state_paths (hAlt : AltPath) (M : Matrix (State D) (State D) ℂ)
    (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    momentG D M R (grp x) = ((C D ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ statePaths D R x,
        if coherent D (fun j => grp (p j)) (fun j => pos (p j)) then
          altWt M (2*R) p * ∏ q ∈ used D (fun j => grp (p j)), (n D q : ℂ)⁻¹ else 0 := by
  unfold momentG
  simp_rw [start_quadratic D hAlt M _ R hR x hx]
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  simp_rw [projected_paths D hAlt M _ R hR x]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have he (ω : Omega D) :
      (if pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω then
        altWt M (2*R) p else 0) =
      altWt M (2*R) p *
        ind (pinned D (fun j => grp (p j)) (fun j => pos (p j)) ω) := by
    unfold ind
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.mul_sum, mul_left_comm, line_average]
  unfold ind
  split_ifs <;> simp [mul_assoc]

end ModelPath484
end


-- 原模块 SupportedPaths484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma altWt_relation (M : Matrix ι ι ℂ) (rel : ι → ι → Prop)
    (hs : ∀ x y, rel x y ↔ rel y x) (n : ℕ) (p : Fin (n+1) → ι) :
    altWt (fun x y => if rel x y then M x y else 0) n p =
      if ∀ j : Fin n, rel (p j.castSucc) (p j.succ) then altWt M n p else 0 := by
  have hf (j : Fin n) :
      (if (j : ℕ) % 2 = 0 then
          (if rel (p j.castSucc) (p j.succ) then M (p j.castSucc) (p j.succ) else 0)
        else star (if rel (p j.succ) (p j.castSucc) then M (p j.succ) (p j.castSucc) else 0)) =
      if rel (p j.castSucc) (p j.succ) then
        (if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
        else star (M (p j.succ) (p j.castSucc))) else 0 := by
    by_cases hj : (j : ℕ)%2 = 0 <;>
      by_cases he : rel (p j.castSucc) (p j.succ) <;>
        simp [hj, he, ← hs (p j.castSucc) (p j.succ)]
  unfold altWt
  simp_rw [hf]
  by_cases h : ∀ j : Fin n, rel (p j.castSucc) (p j.succ)
  · simp [h]
  · rw [ite_eq_right h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

variable (D : Setup)

noncomputable def rawMatrix (κ : State D → State D → ℂ) : Matrix (State D) (State D) ℂ :=
  fun s t => ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ)+1))⁻¹ : ℝ) : ℂ) * κ s t

lemma altWt_AAAof (good : State D → Prop) (κ : State D → State D → ℂ)
    (n : ℕ) (hn : 1 ≤ n) (p : Fin (n+1) → State D) :
    altWt (AAAof D good κ) n p =
      if (∀ j : Fin n, Joined D (p j.castSucc) (p j.succ)) ∧ (∀ j, good (p j)) then
        altWt (rawMatrix D κ) n p else 0 := by
  have hM : AAAof D good κ =
      gate (fun s t => if Joined D s t then rawMatrix D κ s t else 0) good := by
    ext s t
    by_cases hj : Joined D s t <;> by_cases hs : good s <;> by_cases ht : good t <;>
      simp [AAAof, gate, rawMatrix, hj, hs, ht]
  rw [hM]
  rw [altWt_gate (ι := State D)
    (fun s t => if Joined D s t then rawMatrix D κ s t else 0) good n hn p]
  rw [altWt_relation (rawMatrix D κ) (Joined D)
    (fun s t => by simp [Reg.Joined, Finset.inter_comm]) n p]
  split_ifs <;> simp_all

noncomputable def supportedPaths (good : State D → Prop) (R : ℕ) (x : State D) :
    Finset (Fin (2*R+1) → State D) :=
  (statePaths D R x).filter (fun p =>
    coherent D (fun j => grp (p j)) (fun j => pos (p j)) ∧
      (∀ j : Fin (2*R), Joined D (p j.castSucc) (p j.succ)) ∧ ∀ j, good (p j))

lemma moment_supported_paths (hAlt : AltPath) (good : State D → Prop)
    (κ : State D → State D → ℂ) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    momentG D (AAAof D good κ) R (grp x) = ((C D ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ supportedPaths D good R x,
        altWt (rawMatrix D κ) (2*R) p *
          ∏ q ∈ used D (fun j => grp (p j)), (n D q : ℂ)⁻¹ := by
  rw [moment_state_paths D hAlt _ R hR x hx]
  congr 1
  unfold supportedPaths
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [altWt_AAAof D good κ (2*R) (by omega)]
  split_ifs <;> simp_all

end ModelPath484
end


-- 原模块 RootGood484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479

lemma dZ_period484 (t : ℝ) (m : ℤ) : dZ (t + m) = dZ t := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma tests_period484 (X : Data) (k : Kern) (G : Finset (Site X)) (t : ℝ) (m : ℤ) :
    (Test1r X k G (t + m) ∧ Test2r X G (t + m)) ↔
      (Test1r X k G t ∧ Test2r X G t) := by
  have hn (a b : ℕ) : dZ ((a : ℝ) * b * (t + m)) = dZ ((a : ℝ) * b * t) := by
    convert dZ_period484 ((a : ℝ) * b * t) ((a : ℤ) * b * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  have hd (a b c : ℕ) : dZ (((a : ℝ) - b) * c * (t + m)) =
      dZ (((a : ℝ) - b) * c * t) := by
    convert dZ_period484 (((a : ℝ) - b) * c * t) (((a : ℤ) - b) * c * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  simp only [Test1r, Test2r, Int.cast_natCast, hn, hd]

lemma wc_det484 (z : Vec) (hz : Primitive z) : det z (wc z) = 1 := by
  dsimp [det, wc]
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  norm_num only [Nat.cast_one] at h
  simpa only [mul_neg, sub_neg_eq_add] using h.symm

lemma lift_wc484 {ρ : ℝ} (Z : PositionSet ρ) (W : CompanionChoice Z) (z : Z.Pos) :
    r_z W z = tau ρ (wc z.1) / tau ρ z.1 + (det (W.w z) (wc z.1) : ℝ) := by
  have hz := wc_det484 z.1 (Z.primitive z.1 z.2)
  have hw := W.det_one z
  have ht : tau ρ z.1 ≠ 0 := by
    intro h
    have hbounds := (Z.ratio_bounds z.1 z.2 z.1 z.2).1
    rw [h] at hbounds
    norm_num at hbounds
  have h1 : (W.w z).1 = (wc z.1).1 + det (W.w z) (wc z.1) * z.1.1 := by
    dsimp [det] at *
    linear_combination (wc z.1).1 * hw - (W.w z).1 * hz
  have h2 : (W.w z).2 = (wc z.1).2 + det (W.w z) (wc z.1) * z.1.2 := by
    dsimp [det] at *
    linear_combination (wc z.1).2 * hw - (W.w z).2 * hz
  change tau ρ (W.w z) / tau ρ z.1 = _
  apply (div_eq_iff ht).mpr
  rw [add_mul, div_mul_cancel₀ _ ht]
  dsimp [tau]
  have h1' := congrArg (fun a : ℤ => (a : ℝ)) h1
  have h2' := congrArg (fun a : ℤ => (a : ℝ)) h2
  push_cast at h1' h2'
  rw [h1', h2']
  ring

abbrev rootData484 (X : Data) (ν : ℤ) (r : ℝ) (Z : PositionSet ((ν : ℝ)*r))
    (W : CompanionChoice Z) : Data := ⟨X.K, X.J, X.band, X.w, (ν : ℝ)*r, Z, W⟩

lemma good_wc484 (X : Data) (k : Kern) (ν : ℤ) (r : ℝ)
    (Z : PositionSet ((ν : ℝ)*r)) (W : CompanionChoice Z)
    (s : State (setup (rootData484 X ν r Z W))) :
    Good (rootData484 X ν r Z W) k s ↔
      Test1r X k (grp s) (rhoR ν r (pos s).1) ∧
      Test2r X (grp s) (rhoR ν r (pos s).1) := by
  change (Test1r X k (s.1.2 : Finset (Site X)) (r_z W (s.1.1 : Z.Pos)) ∧
    Test2r X (s.1.2 : Finset (Site X)) (r_z W (s.1.1 : Z.Pos))) ↔ _
  rw [lift_wc484 Z W (s.1.1 : Z.Pos)]
  exact tests_period484 X k (s.1.2 : Finset (Site X)) (rhoR ν r (pos s).1) _

end ModelPath484
end


-- 原模块 RootReindex484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

variable (X : Data) (ν : ℤ) (r : ℝ) (Z : PositionSet ((ν : ℝ)*r))
  (W : CompanionChoice Z)

abbrev RX := rootData484 X ν r Z W

noncomputable def forgetState (s : State (setup (RX X ν r Z W))) : Vec × Finset (Site X) :=
  ((pos s).1, grp s)

lemma forgetState_injective : Function.Injective (forgetState X ν r Z W) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · change (s.1.2 : Finset (Site X)) = t.1.2
    exact congrArg (fun a : Vec × Finset (Site X) => a.2) h

noncomputable def forgetPath (R : ℕ) (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) : PathV X R :=
  fun j => forgetState X ν r Z W (p j)

lemma forgetPath_injective (R : ℕ) : Function.Injective (forgetPath X ν r Z W R) := by
  intro p q h
  funext j
  exact forgetState_injective X ν r Z W (congrFun h j)

lemma node_mem (T : ℝ) (p : Vec × Finset (Site X)) :
    p ∈ nodeSet X ν T ↔ p.1 ∈ boxT T ∧ Cnu ν p.1 ∧ IsG (setup X) p.2 := by
  simp only [nodeSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

lemma closed_mem (T : ℝ) (R : ℕ) (p : PathV X R) :
    p ∈ closedPaths X ν T R ↔
      (∀ j, p j ∈ nodeSet X ν T) ∧ (p 0).1 = e1 ∧
        p (Fin.last (2*R)) = p 0 ∧
        ∀ j : Fin (2*R), JoinedG X (p j.castSucc).2 (p j.succ).2 := by
  simp only [closedPaths, Finset.mem_filter, Fintype.mem_piFinset]

lemma Zset_mem484 (A B T s t0 : ℝ) (z : Vec) :
    z ∈ Zset ν A B T s t0 r ↔ z ∈ boxT T ∧ Cnu ν z ∧ InW A B (gEr ν A B s t0 r z) := by
  simp only [Zset, boxT, Finset.mem_filter, InW, and_assoc]

lemma root_state_good_iff (k : Kern) (A B T s t0 : ℝ)
    (hZ : Z.points = Zset ν A B T s t0 r)
    (st : State (setup (RX X ν r Z W))) :
    Good (RX X ν r Z W) k st ↔
      InW A B (gEr ν A B s t0 r (pos st).1) ∧
      Test1r X k (grp st) (rhoR ν r (pos st).1) ∧
      Test2r X (grp st) (rhoR ν r (pos st).1) := by
  have hm : (pos st).1 ∈ Zset ν A B T s t0 r := hZ ▸ (pos st).2
  have hw := ((Zset_mem484 ν r A B T s t0 (pos st).1).mp hm).2.2
  rw [good_wc484]
  exact (and_iff_right hw).symm

lemma site_n484 (q : Site X) : n (setup (RX X ν r Z W)) q = val q + 1 := by
  haveI : NeZero q.2.1 := ⟨(Finset.mem_filter.mp q.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod q.2.1)) = val q + 1
  simp [val, ZMod.card]


def startState484 (G : Finset (Site X)) (hG : IsG (setup X) G) :
    State (setup (RX X ν r Z W)) := ⟨(⟨e1, Z.root_mem⟩, G), hG⟩

noncomputable def rootSupport484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (G : Finset (Site X)) : Finset (PathV X R) :=
  (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p ∧
    Vcond X k ν A B R p (s,t0,r))

lemma supported_to_root484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W)))
    (hp : p ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
      (startState484 X ν r Z W G hG)) :
    forgetPath X ν r Z W R p ∈ rootSupport484 X ν r k A B T s t0 R G := by
  rcases Finset.mem_filter.mp hp with ⟨hp,hcoh,hjoin,hgood⟩
  rcases Finset.mem_filter.mp hp with ⟨_,h0,hlast⟩
  have hm (j : Fin (2*R+1)) :
      (pos (p j)).1 ∈ boxT T ∧ Cnu ν (pos (p j)).1 ∧
        InW A B (gEr ν A B s t0 r (pos (p j)).1) := by
    apply (Zset_mem484 ν r A B T s t0 _).mp
    exact hZ ▸ (pos (p j)).2
  refine Finset.mem_filter.mpr ⟨?_,?_,?_,?_⟩
  · apply (closed_mem X ν T R _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      apply (node_mem X ν T _).mpr
      exact ⟨(hm j).1,(hm j).2.1,(p j).2⟩
    · change (pos (p 0)).1 = e1
      exact congrArg (fun st : State (setup (RX X ν r Z W)) => (pos st).1) h0
    · change forgetState X ν r Z W (p (Fin.last (2*R))) = forgetState X ν r Z W (p 0)
      rw [hlast,h0]
    · exact hjoin
  · change (grp (p 0) : Finset (Site X)) = G
    exact congrArg (fun st : State (setup (RX X ν r Z W)) => (st.1.2 : Finset (Site X))) h0
  · exact hcoh
  · intro j
    exact (root_state_good_iff X ν r Z W k A B T s t0 hZ (p j)).mp (hgood j)


lemma root_to_supported484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G)
    (p : PathV X R) (hp : p ∈ rootSupport484 X ν r k A B T s t0 R G) :
    ∃ q ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
      (startState484 X ν r Z W G hG), forgetPath X ν r Z W R q = p := by
  rcases Finset.mem_filter.mp hp with ⟨hp,hG0,hcoh,hV⟩
  rcases (closed_mem X ν T R p).mp hp with ⟨hnodes,h0,hlast,hjoin⟩
  have hnode (j : Fin (2*R+1)) := (node_mem X ν T (p j)).mp (hnodes j)
  have hz (j : Fin (2*R+1)) : (p j).1 ∈ Z.points := by
    rw [hZ]
    exact (Zset_mem484 ν r A B T s t0 _).mpr
      ⟨(hnode j).1,(hnode j).2.1,(hV j).1⟩
  let q : Fin (2*R+1) → State (setup (RX X ν r Z W)) :=
    fun j => ⟨(⟨(p j).1,hz j⟩,(p j).2),(hnode j).2.2⟩
  have hq : forgetPath X ν r Z W R q = p := rfl
  refine ⟨q,?_,hq⟩
  refine Finset.mem_filter.mpr ⟨?_,?_,?_,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · apply forgetState_injective X ν r Z W
      exact Prod.ext h0 hG0
    · apply forgetState_injective X ν r Z W
      exact hlast.trans (Prod.ext h0 hG0)
  · exact hcoh
  · exact hjoin
  · intro j
    exact (root_state_good_iff X ν r Z W k A B T s t0 hZ (q j)).mpr (hV j)

lemma weight_forget484 (k : Kern) (R : ℕ)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) :
    altWt (rawMatrix (setup (RX X ν r Z W)) (kPsi (RX X ν r Z W) k)) (2*R) p =
      pathW X k R (forgetPath X ν r Z W R p) := by
  rfl

lemma mass_forget484 (R : ℕ)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) :
    (∏ q ∈ used (setup (RX X ν r Z W)) (fun j => grp (p j)),
      (n (setup (RX X ν r Z W)) q : ℂ)⁻¹) =
    ∏ q ∈ sitesOf X R (forgetPath X ν r Z W R p), ((val q : ℂ)+1)⁻¹ := by
  apply Finset.prod_congr rfl
  intro q hq
  rw [site_n484 X ν r Z W (q : Site X)]
  push_cast
  rfl


lemma sum_support_root484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (∑ p ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
        (startState484 X ν r Z W G hG),
      altWt (rawMatrix (setup (RX X ν r Z W)) (kPsi (RX X ν r Z W) k)) (2*R) p *
        ∏ q ∈ used (setup (RX X ν r Z W)) (fun j => grp (p j)),
          (n (setup (RX X ν r Z W)) q : ℂ)⁻¹) =
    ∑ p ∈ rootSupport484 X ν r k A B T s t0 R G,
      pathW X k R p * ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹ := by
  apply Finset.sum_bij (fun p hp => forgetPath X ν r Z W R p)
  · intro p hp
    exact supported_to_root484 X ν r Z W k A B T s t0 R hZ G hG p hp
  · intro p hp q hq hpq
    exact forgetPath_injective X ν r Z W R hpq
  · intro p hp
    obtain ⟨q,hq,he⟩ := root_to_supported484 X ν r Z W k A B T s t0 R hZ G hG p hp
    exact ⟨q,hq,he⟩
  · intro p hp
    rw [weight_forget484 X ν r Z W k R p, mass_forget484 X ν r Z W R p]

lemma rootSupport_sum484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ) (G : Finset (Site X)) :
    (∑ p ∈ rootSupport484 X ν r k A B T s t0 R G,
      pathW X k R p * ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹) =
    ∑ p ∈ (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p),
      pathW X k R p * (if Vcond X k ν A B R p (s,t0,r) then (1 : ℂ) else 0) *
        ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹ := by
  simp only [rootSupport484, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hG : (p 0).2 = G <;> by_cases hC : Coherent X R p <;>
    by_cases hV : Vcond X k ν A B R p (s,t0,r) <;> simp [hG,hC,hV]

end ModelPath484
end


-- 原模块 ModelPathProof484
section
namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

lemma moment_noG484 (D : Setup) (M : Matrix (State D) (State D) ℂ) (R : ℕ)
    (G : Finset D.S) (hG : ¬ IsG D G) : momentG D M R G = 0 := by
  have hz (ω : Omega D) : uomG D ω G = 0 := by
    unfold uomG
    apply Finset.sum_eq_zero
    intro s hs
    have h : ¬ (pos s = D.root ∧ grp s = G) := by
      intro h
      apply hG
      exact h.2 ▸ s.2
    rw [ite_eq_right h]
  simp [momentG,hz]

theorem modelPath (hAlt : AltPath) : ModelPath := by
  intro X k ν A B T s t0 r Z W R G hR hZ
  let Xr := rootData484 X ν r Z W
  by_cases hG : IsG (setup X) G
  · let x := startState484 X ν r Z W G hG
    have hx : pos x = (setup Xr).root := rfl
    have he := moment_supported_paths (setup Xr) hAlt (Good Xr k) (kPsi Xr k) R hR x hx
    change momentG (setup Xr) (AAAof (setup Xr) (Good Xr k) (kPsi Xr k)) R (grp x) = _
    rw [he]
    change ((C (setup X)^2 : ℝ) : ℂ) * _ = _
    congr 1
    exact (sum_support_root484 X ν r Z W k A B T s t0 R hZ G hG).trans
      (rootSupport_sum484 X ν r k A B T s t0 R G)
  · have hG' : ¬ IsG (setup Xr) G := hG
    rw [moment_noG484 (setup Xr) _ R G hG']
    have hp : (closedPaths X ν T R).filter
        (fun p => (p 0).2 = G ∧ Coherent X R p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp,h0,hcoh⟩
      have hm := ((closed_mem X ν T R p).mp hp).1 0
      have hg := ((node_mem X ν T (p 0)).mp hm).2.2
      exact hG (h0 ▸ hg)
    rw [hp]
    simp

end ModelPath484
end


-- 原模块 RootDecompPins492
section
/-! Nonempty finite binding pins for the unchanged n49 definitions. -/
namespace RootDecompPins492
open Reg Count Dirty Engine EngineRoot RootDecomp479

noncomputable section

def singletonPositions : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    have h : z = e1 := Finset.mem_singleton.mp hz
    subst z
    norm_num [Primitive, e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z; subst z'
    norm_num [tau, e1]

def singletonCompanions : CompanionChoice singletonPositions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have hz : z.val = e1 := Finset.mem_singleton.mp z.property
    simp [hz, det, e1]

abbrev X : Data := ⟨1, 1, fun _ => {2, 3, 5}, fun _ => 0, 0,
  singletonPositions, singletonCompanions⟩

def q2 : Site X := ⟨0, 2, by norm_num [P, X]⟩
def q3 : Site X := ⟨0, 3, by norm_num [P, X]⟩
def q5 : Site X := ⟨0, 5, by norm_num [P, X]⟩

open Classical in def G23 : Finset (Site X) := {q2, q3}
open Classical in def G25 : Finset (Site X) := {q2, q5}

def coherentPath : PathV X 1 := ![(e1, G23), ((3, 2), G25), (e1, G23)]
def incoherentPath : PathV X 1 := ![(e1, G23), ((1, 1), G25), (e1, G23)]

def k : Kern := ⟨1024, 2, fun _ => 1, fun _ => 1, fun _ => 0⟩

open Classical in
/-- Every conjunct is a closed conclusion. Both paths are genuine closed joined paths.
The good root uses both tests; at the second root only Test1 rejects the path. -/
def Pins : Prop :=
  X.K = 1 ∧ X.J = 1 ∧ X.band 0 = {2, 3, 5} ∧
  coherentPath 0 = (e1, {q2, q3}) ∧
  coherentPath 1 = ((3, 2), {q2, q5}) ∧ coherentPath 2 = coherentPath 0 ∧
  coherentPath ∈ closedPaths X 1 3 1 ∧ incoherentPath ∈ closedPaths X 1 3 1 ∧
  sitesOf X 1 coherentPath = {q2, q3, q5} ∧
  primesOf X 1 coherentPath = {2, 3, 5} ∧
  lambdaOf X 1 coherentPath 2 = none ∧ lambdaOf X 1 coherentPath 3 = none ∧
  lambdaOf X 1 coherentPath 5 = some 4 ∧ lambdaOf X 1 coherentPath 7 = none ∧
  cOf (18, 5) = 7 ∧ LineCond X 1 1 coherentPath (18, 5) ∧
  ¬ LineCond X 1 1 coherentPath (18, 7) ∧
  ¬ LineCond X (-1) 1 coherentPath (18, 5) ∧
  Coherent X 1 coherentPath ∧ ¬ Coherent X 1 incoherentPath ∧
  ¬ LineCond X 1 1 incoherentPath (18, 5) ∧
  (closedPaths X 1 1 1).card = 48 ∧
  (1024 : ℝ) ^ (0.2 : ℝ) = 4 ∧ (1024 : ℝ) ^ (-0.7 : ℝ) = 1 / 128 ∧
  (2, 1, (1/5 : ℝ)) ∈ rootBox ∧ (2, 1, (0 : ℝ)) ∈ rootBox ∧
  rhoR 1 (1/5) e1 = -1/5 ∧ rhoR 1 (1/5) (3, 2) = 4/13 ∧
  (∀ j : Fin 3,
    Test1r X k (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1)) ∧
  Vcond X k 1 1 1 1 coherentPath (2, 1, 1/5) ∧
  (∀ j : Fin 3, InW 1 1 (gEr 1 1 1 2 1 0 (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 0 (coherentPath j).1)) ∧
  ¬ Test1r X k G23 (rhoR 1 0 e1) ∧
  ¬ Vcond X k 1 1 1 1 coherentPath (2, 1, 0)

end
end RootDecompPins492
end


-- 原模块 RootDecompCountProof492
section
namespace RootDecompCountProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- A separate computable finite encoding, then a membership proof connecting it
-- to the actual closedPaths. Its cardinality is checked by the kernel.
def codeNodes : Finset (Vec × Finset (Site X)) :=
  (((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).filter
    (fun z => Int.gcd z.1 z.2 = 1)) ×ˢ
  (Finset.univ.filter (fun G : Finset (Site X) => G.card = 2))

def codePaths : Finset (Fin 3 → Vec × Finset (Site X)) :=
  (Fintype.piFinset (fun _ => codeNodes)).filter (fun p =>
    (p 0).1 = e1 ∧ p 2 = p 0 ∧
    ((p 0).2 ∩ (p 1).2).card = 1 ∧ ((p 1).2 ∩ (p 2).2).card = 1)

lemma code_card : codePaths.card = 48 := by decide +kernel

lemma isG_iff (G : Finset (Site X)) : IsG (setup X) G ↔ G.card = 2 := by
  classical
  have hf : G.filter (fun q : Site X => q.1 = 0) = G := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Subsingleton.elim _ _
  change (∀ i : Fin 1, (G.filter (fun q : Site X => q.1 = i)).card = 2) ↔ _
  simp only [Fin.forall_fin_one, hf]

lemma joined_iff (G H : Finset (Site X)) : JoinedG X G H ↔ (G ∩ H).card = 1 := by
  classical
  have hf : (G ∩ H).filter (fun q : Site X => q.1 = 0) = G ∩ H := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Subsingleton.elim _ _
  change (∀ i : Fin 1, ((G ∩ H).filter (fun q : Site X => q.1 = i)).card = 1) ↔ _
  simp only [Fin.forall_fin_one, hf]

lemma nodes_eq : nodeSet X 1 1 = codeNodes := by
  classical
  have hb : boxT 1 = Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 := by norm_num [boxT]
  ext x
  rcases x with ⟨z, G⟩
  constructor
  · intro hx
    obtain ⟨hz, hG⟩ := Finset.mem_product.mp hx
    obtain ⟨hbox, hC⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hIsG⟩ := Finset.mem_filter.mp hG
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨hb ▸ hbox, hC.1⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (isG_iff G).mp hIsG⟩
  · intro hx
    obtain ⟨hz, hG⟩ := Finset.mem_product.mp hx
    obtain ⟨hbox, hprim⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hG
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨hb.symm ▸ hbox, hprim, ?_⟩
      simp
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (isG_iff G).mpr hcard⟩

lemma paths_eq : closedPaths X 1 1 1 = codePaths := by
  classical
  ext p
  simp only [closedPaths, codePaths, Finset.mem_filter, Fintype.mem_piFinset, nodes_eq, joined_iff]
  simp [Fin.forall_fin_succ, Fin.last]

end RootDecompCountProof492
end


-- 原模块 RootDecompPinsProof492
section
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma pow_range : (1024 : ℝ) ^ (0.2 : ℝ) = 4 := by
  have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma pow_threshold : (1024 : ℝ) ^ (-0.7 : ℝ) = 1/128 := by
  have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma rho_e1 (r : ℝ) : rhoR 1 r e1 = -r := by
  have hw : wc e1 = (0, 1) := by
    norm_num [wc, e1, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]
  norm_num [tau, e1]

lemma rho_middle : rhoR 1 (1/5) (3, 2) = 4/13 := by
  have hw : wc (3, 2) = (1, 1) := by
    norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]
  norm_num [tau]

lemma test2_all (G : Finset (Site X)) (r : ℝ) : Test2r X G r := by
  classical
  intro I hI
  have hIeq : I = {0} := by
    obtain ⟨i, hi⟩ := hI
    fin_cases i
    ext j
    fin_cases j
    simp_all
  have ht : TfTuples X I = {fun _ => 1} := by
    ext x
    simp only [TfTuples, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      fin_cases i
      simpa [hIeq] using h 0
    · intro h
      subst x
      intro i
      fin_cases i
      simp [hIeq]
  refine ⟨TfTuples X I, Finset.Subset.rfl, ?_, ?_⟩
  · have hf : (Finset.univ.filter (fun i : Fin X.K => i ∉ I)) = ∅ := by
      ext i
      fin_cases i
      simp [hIeq]
    rw [ht]
    simp only [Finset.sum_singleton, hf, Finset.prod_empty]
    norm_num [X]
  · intro x hx hnot
    exact False.elim (hnot hx)

@[simp] lemma q23ne : q2 ≠ q3 := by decide
@[simp] lemma q25ne : q2 ≠ q5 := by decide
@[simp] lemma q35ne : q3 ≠ q5 := by decide
@[simp] lemma q32ne : q3 ≠ q2 := by decide
@[simp] lemma q52ne : q5 ≠ q2 := by decide
@[simp] lemma q53ne : q5 ≠ q3 := by decide
@[simp] lemma val2 : val q2 = 2 := rfl
@[simp] lemma val3 : val q3 = 3 := rfl
@[simp] lemma val5 : val q5 = 5 := rfl

@[simp] lemma diff232 : G23 \ {q2} = {q3} := by
  classical
  ext q
  simp only [G23, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact False.elim (hn h)
    · exact h
  · intro h
    subst q
    exact ⟨Or.inr rfl, q32ne⟩
@[simp] lemma diff233 : G23 \ {q3} = {q2} := by
  classical
  ext q
  simp only [G23, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact h
    · exact False.elim (hn h)
  · intro h
    subst q
    exact ⟨Or.inl rfl, q23ne⟩
@[simp] lemma diff252 : G25 \ {q2} = {q5} := by
  classical
  ext q
  simp only [G25, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact False.elim (hn h)
    · exact h
  · intro h
    subst q
    exact ⟨Or.inr rfl, q52ne⟩
@[simp] lemma diff255 : G25 \ {q5} = {q2} := by
  classical
  ext q
  simp only [G25, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact h
    · exact False.elim (hn h)
  · intro h
    subst q
    exact ⟨Or.inl rfl, q25ne⟩

lemma omission23 (D : ℕ) : IsOmission X G23 D ↔ D = 2 ∨ D = 3 := by
  classical
  constructor
  · rintro ⟨o, ho, rfl⟩
    have h := (ho 0).1
    simp only [G23, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have he : o = fun _ => q2 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
    · have he : o = fun _ => q3 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
  · rintro (rfl | rfl)
    · refine ⟨fun _ => q3, ?_, ?_⟩
      · intro i; fin_cases i; simp [G23, q3]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
    · refine ⟨fun _ => q2, ?_, ?_⟩
      · intro i; fin_cases i; simp [G23, q2]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto

lemma omission25 (D : ℕ) : IsOmission X G25 D ↔ D = 2 ∨ D = 5 := by
  classical
  constructor
  · rintro ⟨o, ho, rfl⟩
    have h := (ho 0).1
    simp only [G25, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have he : o = fun _ => q2 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
    · have he : o = fun _ => q5 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
  · rintro (rfl | rfl)
    · refine ⟨fun _ => q5, ?_, ?_⟩
      · intro i; fin_cases i; simp [G25, q5]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
    · refine ⟨fun _ => q2, ?_, ?_⟩
      · intro i; fin_cases i; simp [G25, q2]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto

lemma test1_end : Test1r X k G23 (-1/5) := by
  classical
  intro D hD hlo hhi l hl hle
  have hD' := (omission23 D).mp hD
  change (l : ℝ) ≤ (1024 : ℝ) ^ (0.2 : ℝ) at hle
  rw [pow_range] at hle
  have hl4 : l ≤ 4 := by exact_mod_cast hle
  have hls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  change (1024 : ℝ) ^ (-0.7 : ℝ) < _
  rw [pow_threshold]
  rcases hD' with rfl | rfl <;>
    rcases hls with rfl | rfl | rfl | rfl <;> norm_num [dZ, round]

lemma test1_middle : Test1r X k G25 (4/13) := by
  classical
  intro D hD hlo hhi l hl hle
  have hD' := (omission25 D).mp hD
  have hD2 : D = 2 := by rcases hD' with h | h; exact h; subst D; norm_num [k] at hhi
  subst D
  change (l : ℝ) ≤ (1024 : ℝ) ^ (0.2 : ℝ) at hle
  rw [pow_range] at hle
  have hl4 : l ≤ 4 := by exact_mod_cast hle
  have hls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  change (1024 : ℝ) ^ (-0.7 : ℝ) < _
  rw [pow_threshold]
  rcases hls with rfl | rfl | rfl | rfl <;> norm_num [dZ, round]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

@[simp] lemma cof_good : cOf (18, 5) = 7 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
@[simp] lemma cof_bad : cOf (18, 7) = 5 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma inv2_5 : (2 : ZMod 5)⁻¹ = 3 := by apply ZMod.inv_eq_of_mul_eq_one; decide
lemma inv3_5 : (3 : ZMod 5)⁻¹ = 2 := by apply ZMod.inv_eq_of_mul_eq_one; decide

lemma line5_middle : lineP 5 (3, 2) = some 4 := by
  norm_num [lineP]
  rw [inv2_5]
  decide

lemma lambda_fixed (q : ℕ) (l : Option (ZMod q))
    (ho : ∃ j : Fin 3, ∃ t ∈ (coherentPath j).2, val t = q)
    (hl : ∀ (j : Fin 3) (t : Site X), t ∈ (coherentPath j).2 → val t = q →
      lineP q (coherentPath j).1 = l) :
    lambdaOf X 1 coherentPath q = l := by
  classical
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨t, ht, hval⟩ := Classical.choose_spec ho
  exact hl (Classical.choose ho) t ht hval

lemma lambda2 : lambdaOf X 1 coherentPath 2 = none := by
  apply lambda_fixed 2 none
  · exact ⟨0, q2, by simp [coherentPath, G23], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    decide

lemma lambda3 : lambdaOf X 1 coherentPath 3 = none := by
  apply lambda_fixed 3 none
  · exact ⟨0, q3, by simp [coherentPath, G23], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    decide

lemma lambda5 : lambdaOf X 1 coherentPath 5 = some 4 := by
  apply lambda_fixed 5 (some 4)
  · exact ⟨1, q5, by simp [coherentPath, G25], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    exact line5_middle

lemma lambda7 : lambdaOf X 1 coherentPath 7 = none := by
  classical
  unfold lambdaOf
  have hn : ¬ ∃ j : Fin 3, ∃ t ∈ (coherentPath j).2, val t = 7 := by
    norm_num [Fin.exists_fin_succ, coherentPath, G23, G25, val, q2, q3, q5, P, X]
  rw [dite_eq_right hn]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma path_coherent : Coherent X 1 coherentPath := by
  classical
  norm_num [Coherent, Fin.forall_fin_succ, coherentPath, G23, G25, e1, lineP, val, q2, q3, q5]
  decide

lemma path_incoherent : ¬ Coherent X 1 incoherentPath := by
  classical
  intro h
  have h' := h 0 1 q2 (by simp [incoherentPath, G23]) (by simp [incoherentPath, G25])
  change lineP 2 e1 = lineP 2 (1, 1) at h'
  exact (by decide : lineP 2 e1 ≠ lineP 2 (1, 1)) h'

lemma line_good : LineCond X 1 1 coherentPath (18, 5) := by
  classical
  have he : ∀ q ∈ G23, ellP (val q) 1 18 (cOf (18, 5)) = lineP (val q) e1 := by
    intro q hq
    simp only [G23, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · change ellP 2 1 18 (cOf (18, 5)) = lineP 2 e1
      rw [cof_good]
      decide
    · change ellP 3 1 18 (cOf (18, 5)) = lineP 3 e1
      rw [cof_good]
      decide
  have hm : ∀ q ∈ G25, ellP (val q) 1 18 (cOf (18, 5)) = lineP (val q) (3, 2) := by
    intro q hq
    simp only [G25, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · change ellP 2 1 18 (cOf (18, 5)) = lineP 2 (3, 2)
      rw [cof_good]
      decide
    · change ellP 5 1 18 (cOf (18, 5)) = lineP 5 (3, 2)
      rw [cof_good]
      norm_num [ellP, lineP]
      simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
      decide
  intro j
  fin_cases j
  · exact he
  · exact hm
  · exact he

lemma line_bad : ¬ LineCond X 1 1 coherentPath (18, 7) := by
  classical
  intro h
  have h' := h 1 q5 (by simp [coherentPath, G25])
  have hn : ellP 5 1 18 5 ≠ lineP 5 (3, 2) := by
    norm_num [ellP, lineP]
    simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
    decide
  change ellP 5 1 18 (cOf (18, 7)) = lineP 5 (3, 2) at h'
  rw [cof_bad] at h'
  exact hn h'

lemma line_sign : ¬ LineCond X (-1) 1 coherentPath (18, 5) := by
  classical
  intro h
  have h' := h 1 q5 (by simp [coherentPath, G25])
  have hn : ellP 5 (-1) 18 7 ≠ lineP 5 (3, 2) := by
    norm_num [ellP, lineP]
    simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
    decide
  change ellP 5 (-1) 18 (cOf (18, 5)) = lineP 5 (3, 2) at h'
  rw [cof_good] at h'
  exact hn h'

lemma line_incoherent : ¬ LineCond X 1 1 incoherentPath (18, 5) := by
  classical
  intro h
  have h' := h 1 q2 (by simp [incoherentPath, G25])
  have hn : ellP 2 1 18 7 ≠ lineP 2 (1, 1) := by decide
  change ellP 2 1 18 (cOf (18, 5)) = lineP 2 (1, 1) at h'
  rw [cof_good] at h'
  exact hn h'

lemma sites : sitesOf X 1 coherentPath = {q2, q3, q5} := by
  classical
  ext q
  norm_num [sitesOf, Fin.exists_fin_succ, coherentPath, G23, G25]
  tauto

lemma primes : primesOf X 1 coherentPath = {2, 3, 5} := by
  classical
  rw [primesOf, sites]
  norm_num [val, q2, q3, q5]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma tests_good (j : Fin 3) :
    Test1r X k (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) := by
  fin_cases j
  · change Test1r X k G23 (rhoR 1 (1/5) e1) ∧ Test2r X G23 (rhoR 1 (1/5) e1)
    rw [rho_e1]
    exact ⟨by simpa only [neg_div] using test1_end, test2_all _ _⟩
  · change Test1r X k G25 (rhoR 1 (1/5) (3, 2)) ∧ Test2r X G25 (rhoR 1 (1/5) (3, 2))
    rw [rho_middle]
    exact ⟨test1_middle, test2_all _ _⟩
  · change Test1r X k G23 (rhoR 1 (1/5) e1) ∧ Test2r X G23 (rhoR 1 (1/5) e1)
    rw [rho_e1]
    exact ⟨by simpa only [neg_div] using test1_end, test2_all _ _⟩

lemma vcond_good : Vcond X k 1 1 1 1 coherentPath (2, 1, 1/5) := by
  intro j
  refine ⟨?_, (tests_good j).1, (tests_good j).2⟩
  fin_cases j <;> norm_num [InW, gEr, tau, coherentPath, e1]

lemma bad_root_others (j : Fin 3) :
    InW 1 1 (gEr 1 1 1 2 1 0 (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 0 (coherentPath j).1) := by
  refine ⟨?_, test2_all _ _⟩
  fin_cases j <;> norm_num [InW, gEr, tau, coherentPath, e1]

lemma bad_test1 : ¬ Test1r X k G23 (rhoR 1 0 e1) := by
  intro h
  have hd : IsOmission X G23 2 := (omission23 2).mpr (Or.inl rfl)
  have hf := h 2 hd (by norm_num [k]) (by norm_num [k]) 1 (by decide)
    (by norm_num [k, pow_range])
  rw [rho_e1] at hf
  norm_num [k, pow_threshold, dZ, round] at hf

lemma vcond_bad : ¬ Vcond X k 1 1 1 1 coherentPath (2, 1, 0) := by
  intro h
  exact bad_test1 (h 0).2.1

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma isG23 : IsG (setup X) G23 := by
  apply (RootDecompCountProof492.isG_iff G23).mpr
  norm_num [G23]

lemma isG25 : IsG (setup X) G25 := by
  apply (RootDecompCountProof492.isG_iff G25).mpr
  norm_num [G25]

lemma joined2325 : JoinedG X G23 G25 := by
  apply (RootDecompCountProof492.joined_iff G23 G25).mpr
  norm_num [G23, G25]

lemma joined2523 : JoinedG X G25 G23 := by
  apply (RootDecompCountProof492.joined_iff G25 G23).mpr
  rw [Finset.inter_comm]
  exact (RootDecompCountProof492.joined_iff G23 G25).mp joined2325

lemma node_end : (e1, G23) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT, e1]
    · norm_num [Cnu, Primitive, e1]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG23⟩

lemma node_middle : ((3, 2), G25) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT]
    · norm_num [Cnu, Primitive]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG25⟩

lemma node_bad_middle : ((1, 1), G25) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT]
    · norm_num [Cnu, Primitive]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG25⟩

lemma closed_coherent : coherentPath ∈ closedPaths X 1 3 1 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    fin_cases j
    · exact node_end
    · exact node_middle
    · exact node_end
  · intro j
    fin_cases j
    · exact joined2325
    · exact joined2523

lemma closed_incoherent : incoherentPath ∈ closedPaths X 1 3 1 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    fin_cases j
    · exact node_end
    · exact node_bad_middle
    · exact node_end
  · intro j
    fin_cases j
    · exact joined2325
    · exact joined2523

lemma path_card : (closedPaths X 1 1 1).card = 48 := by
  rw [RootDecompCountProof492.paths_eq]
  exact RootDecompCountProof492.code_card

theorem pins : RootDecompPins492.Pins := by
  classical
  unfold RootDecompPins492.Pins
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, closed_coherent, closed_incoherent,
    sites, primes, lambda2, lambda3, lambda5, lambda7, cof_good, line_good,
    line_bad, line_sign, path_coherent, path_incoherent, line_incoherent,
    path_card, pow_range, pow_threshold, ?_, ?_, ?_, rho_middle,
    tests_good, vcond_good, bad_root_others, bad_test1, vcond_bad⟩
  · norm_num [rootBox]
  · norm_num [rootBox]
  · simpa only [neg_div] using rho_e1 (1/5)

end RootDecompPinsProof492
end


-- 原模块 RootImZero479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen ImZero; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ImZero : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ),
    (momentA X k L A0 ν A B R).im = 0

end RootDecomp479
end


-- 原模块 Rev489ImZero
section
namespace Rev489
open Reg Count Dirty Engine EngineRoot Matrix

/-- Independent reviewer check of the frozen `RootDecomp479.ImZero`. -/
theorem imZero : RootDecomp479.ImZero := by
  intro X k L A0 ν A B R
  unfold momentA
  have hP : ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R).IsHermitian :=
    (Matrix.isHermitian_mul_conjTranspose_self (AAnu X k L A0 ν A B)).pow R
  have hdiag : ∀ x, (((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x).im = 0 := by
    intro x
    exact Complex.conj_eq_iff_im.mp (hP.apply x x)
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.im_sum]
  simp [hdiag]

end Rev489
end


-- 原模块 RootArithPath479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen ArithPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ArithPath : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ) (R : ℕ),
    ν ≠ 0 → 0 < A → 0 < B → 1 ≤ R →
    (∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν) →
    k.cmp = cmpM1 L A0 k.Y →
    PathBoundAt ν k A B T R →
    momentA X k L A0 ν A B R =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ closedPaths X ν T R, pathW X k R p * ((Ncount X k ν A B R p : ℕ) : ℂ)

end RootDecomp479
end


-- 原模块 APMeasure496
section
namespace APMeasure496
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


end APMeasure496
end


-- 原模块 APFourier496
section
open MeasureTheory Set AddCircle Engine Dirty

open scoped Classical

namespace APFourier496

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

end APFourier496
end


-- 原模块 APKernel496
section
open Count Dirty Engine
open scoped Classical

namespace APKernel496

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
      rw [PsiCompNu, APFourier496.cmpNu_zero L A0 k.Y ν _ hν hf hM, mul_zero]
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
      rw [PsiCompNu, PsiComp, he, hq, hf, APFourier496.cmpNu_mul L A0 k.Y ν _ hν hM hNu, hk]
    refine ⟨hraw,hcomp,?_⟩
    rw [PsiNu,hraw,hcomp]
    simp only [PsiRaw,PsiComp,Psi,mul_sub]
  · have he0 : env k z z' D a b = 0 := by simp only [env, ite_eq_right hD]
    simp only [PsiRawNu,PsiRaw,PsiCompNu,PsiComp,PsiNu,Psi,he,he0,
      Complex.ofReal_zero,zero_mul,sub_self,and_self]

end APKernel496
end


-- 原模块 APGeometry496
section
namespace APGeometry496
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

theorem image_incidence (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    ν ∣ Count.det (u, v) (gE ν u c v d z) := by
  refine ⟨-z.2, ?_⟩
  dsimp [Count.det, gE]
  linear_combination -ν * z.2 * h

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

theorem incidence_iff (ν u c v d : ℤ) (z Q : Vec) (hz : Cnu ν z) :
    ν ∣ Count.det (gE ν u c v d z) Q ↔ ν ∣ Count.det (u, v) Q := by
  have heq : Count.det (gE ν u c v d z) Q =
      z.1 * Count.det (u, v) Q + ν * (z.2 * (d * Q.1 - c * Q.2)) := by
    dsimp [Count.det, gE]
    ring
  rw [heq]
  have hm : ν ∣ ν * (z.2 * (d * Q.1 - c * Q.2)) := dvd_mul_right ν _
  constructor
  · intro hd
    have hd' : ν ∣ z.1 * Count.det (u, v) Q := by
      simpa only [add_sub_cancel_right] using dvd_sub hd hm
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hz.2).symm.dvd_of_dvd_mul_left hd'
  · intro hd
    exact dvd_add (dvd_mul_of_dvd_right hd z.1) hm

theorem first_coord (ν u c v d : ℤ) (hu : u ≠ 0) (z : Vec) :
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z := by
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  dsimp [gE, tau]
  push_cast
  field_simp
  <;> ring

theorem ratio (ν u c v d : ℤ) (hu : u ≠ 0) (hg : u * d - c * v = 1)
    (z w : Vec) (hq : 0 < (gE ν u c v d z).1) (hzw : Count.det z w = 1)
    (cQ dQ : ℤ) (hc : (gE ν u c v d z).1 * dQ - (gE ν u c v d z).2 * cQ = 1) :
    ∃ m : ℤ, (-ν * cQ : ℝ) / (gE ν u c v d z).1 -
      tau ((ν : ℝ) * c / u) w / tau ((ν : ℝ) * c / u) z = m := by
  have hd : (gE ν u c v d z).1 * (gE ν u c v d w).2 -
      (gE ν u c v d z).2 * (gE ν u c v d w).1 = -ν := by
    calc
      _ = -ν * (u * d - c * v) * Count.det z w := by dsimp [gE, Count.det]; ring
      _ = -ν := by rw [hg, hzw]; ring
  let h : ℤ := dQ * (gE ν u c v d w).1 - cQ * (gE ν u c v d w).2
  have hh : (gE ν u c v d w).1 + ν * cQ = h * (gE ν u c v d z).1 := by
    dsimp [h]
    linear_combination -(gE ν u c v d w).1 * hc + cQ * hd
  have hqr : ((gE ν u c v d z).1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hz := first_coord ν u c v d hu z
  have hw := first_coord ν u c v d hu w
  have htz : tau ((ν : ℝ) * c / u) z ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    exact hqr hz
  have hhr : ((gE ν u c v d w).1 : ℝ) + (ν : ℝ) * cQ =
      (h : ℝ) * (gE ν u c v d z).1 := by exact_mod_cast hh
  refine ⟨-h, ?_⟩
  push_cast
  apply (div_sub_div _ _ hqr htz).trans
  apply (div_eq_iff (mul_ne_zero hqr htz)).2
  rw [hz] at hhr ⊢
  rw [hw] at hhr
  linear_combination -tau ((ν : ℝ) * c / u) z * hhr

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

end APGeometry496
end


-- 原模块 APBase496
section
namespace APBase496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APGeometry496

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

lemma det_trans (ν : ℤ) (U V W : Vec) (hV : Primitive V)
    (hUV : ν ∣ det U V) (hVW : ν ∣ det V W) : ν ∣ det U W := by
  obtain ⟨a,b,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hV
  have he : det U W = (a*U.1+b*U.2)*det V W + (a*W.1+b*W.2)*det U V := by
    dsimp [det]
    linear_combination -(U.1*W.2-U.2*W.1)*h
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hVW _) (dvd_mul_of_dvd_right hUV _)

lemma det_swap (ν : ℤ) (U V : Vec) : ν ∣ det U V ↔ ν ∣ det V U := by
  have h : det V U = -det U V := by dsimp [det]; ring
  rw [h, dvd_neg]

end APBase496
end


-- 原模块 APGood496
section
namespace APGood496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APGeometry496 APBase496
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

lemma wc_det (z : Vec) (hz : Primitive z) : det z (wc z) = 1 := by
  dsimp [det, wc]
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  norm_num only [Nat.cast_one] at h
  simpa only [mul_neg, sub_neg_eq_add] using h.symm

lemma slope_tests (X : Data) (k : Kern) (G : Finset (Site X))
    (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Primitive z) (hU : 0 < (image ν Q z).1)
    (cU dU : ℤ) (hc : (image ν Q z).1*dU-(image ν Q z).2*cU=1) :
    (Test1r X k G (-(ν : ℝ)*cU/(image ν Q z).1) ∧
      Test2r X G (-(ν : ℝ)*cU/(image ν Q z).1)) ↔
    Test1r X k G (rhoR ν ((cOf Q : ℝ)/Q.1) z) ∧
      Test2r X G (rhoR ν ((cOf Q : ℝ)/Q.1) z) := by
  obtain ⟨m,hm⟩ := APGeometry496.ratio ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (ne_of_gt hu) (canonical Q hQ hu).2.2 z (wc z) hU (wc_det z hz) cU dU hc
  have he : -(ν : ℝ)*cU/(image ν Q z).1 =
      rhoR ν ((cOf Q : ℝ)/Q.1) z + m := by
    dsimp [rhoR]
    simp only [image, mul_div_assoc] at hm ⊢
    linarith
  rw [he]
  exact tests_period X k G _ m

lemma good_image (X : Data) (k : Kern) (G : Finset (Site X))
    (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Cnu ν z) (hU : 0 < (image ν Q z).1) :
    GoodA X k ν (image ν Q z) G ↔
      Test1r X k G (rhoR ν ((cOf Q : ℝ)/Q.1) z) ∧
        Test2r X G (rhoR ν ((cOf Q : ℝ)/Q.1) z) := by
  constructor
  · rintro ⟨cU,dU,hc,h1,h2⟩
    exact (slope_tests X k G ν Q z hQ hu hz.1 hU cU dU hc).mp ⟨h1,h2⟩
  · intro ht
    have hp := image_primitive ν Q z hQ hu hz
    have hc := (canonical (image ν Q z) hp hU).2.2
    have ht' := (slope_tests X k G ν Q z hQ hu hz.1 hU
      (cOf (image ν Q z)) (dRoot (image ν Q z)) (by simpa [mul_comm] using hc)).mpr ht
    exact ⟨cOf (image ν Q z),dRoot (image ν Q z),by simpa [mul_comm] using hc,ht'.1,ht'.2⟩

lemma image_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (hz : Primitive z) (q : Site X) :
    (val q : ℤ) ∣ (image ν Q z).1 ↔
      ellP (val q) ν Q.1 (cOf Q) = lineP (val q) z := by
  haveI : Fact (Nat.Prime (val q)) := ⟨site_prime q⟩
  rw [APGeometry496.divisibility ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (canonical Q hQ hu).2.2 (val q) (hband q.1 q.2.1 q.2.2) z hz]
  exact eq_comm

lemma kernel_image (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ)
    (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (z z' : Vec) (G H : Finset (Site X)) :
    (edgeC X : ℂ) * PsiNu k L A0 ν (image ν Q z) (image ν Q z')
      (DprodG X G H) (aprodG X G H) (bprodG X G H) = stepW X k z z' G H := by
  rw [(APKernel496.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
    (canonical Q hQ hu).2.2 (APMeasure496.measurableSet_M1 L A0 k.Y)
    (APMeasure496.measurableSet_M1nu L A0 k.Y ν) z z' _ _ _
    (list_coprime X ν hband G H)).2.2]
  rfl

end APGood496
end


-- 原模块 APWalk496
section
namespace APWalk496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def walkW (M : Matrix ι ι ℂ) (R : ℕ) (a : Fin (2*R+1) → ι) : ℂ :=
  ∏ j : Fin (2*R), if (j : ℕ)%2=0 then M (a j.castSucc) (a j.succ)
    else star (M (a j.succ) (a j.castSucc))

noncomputable def walks (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) :
    Finset (Fin (2*R+1) → ι) := Finset.univ.filter (fun a => a (Fin.last (2*R)) = a 0)

lemma trace_walks (hAlt : AltPath) (M : Matrix ι ι ℂ) (R : ℕ) :
    (∑ x, ((M * Mᴴ)^R) x x) = ∑ a ∈ walks ι R, walkW M R a := by
  have he (x : ι) := hAlt ι M R x x
  simp_rw [he, Finset.sum_filter]
  change (∑ x, ∑ a : Fin (2*R+1) → ι,
    if a 0 = x ∧ a (Fin.last (2*R)) = x then walkW M R a else 0) = _
  rw [Finset.sum_comm]
  unfold walks
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (a 0)]
  · simp
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

lemma arithmetic_walks (hAlt : AltPath) (X : Data) (k : Kern) (L A0 : ℝ)
    (ν : ℤ) (A B : ℝ) (R : ℕ) :
    momentA X k L A0 ν A B R = ((C (setup X)^2 : ℝ) : ℂ) *
      ∑ a ∈ walks (AState X A B) R, walkW (AAnu X k L A0 ν A B) R a := by
  unfold momentA
  rw [trace_walks hAlt]

lemma AAnu_entry (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (x y : AState X A B)
    (hg : GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y))
    (hj : JoinedG X (grpA x) (grpA y)) :
    AAnu X k L A0 ν A B x y = (edgeC X : ℂ) *
      PsiNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
        (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y)) := by
  simp only [AAnu, ite_eq_left hg, KK, kNuRaw, kNuComp, ite_eq_left hj, PsiNu, mul_sub]

lemma AAnu_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ)
    (hν : ν ≠ 0) (A B : ℝ) (x y : AState X A B)
    (h : AAnu X k L A0 ν A B x y ≠ 0) :
    GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) ∧
      JoinedG X (grpA x) (grpA y) ∧ ν ∣ Count.det (posA x) (posA y) := by
  have hg : GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) := by
    by_contra hn
    exact h (by simp [AAnu, hn])
  have hj : JoinedG X (grpA x) (grpA y) := by
    by_contra hn
    exact h (by simp [AAnu, hg, KK, kNuRaw, kNuComp, hn])
  refine ⟨hg.1,hg.2,hj,?_⟩
  by_contra hd
  have hz := (APKernel496.vanish L A0 k ν hν
    (APMeasure496.measurableSet_M1nu L A0 k.Y ν) (posA x) (posA y) (DprodG X (grpA x) (grpA y))
    (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y)) hd).2.2
  exact h (by rw [AAnu_entry X k L A0 ν A B x y hg hj, hz, mul_zero])

lemma walk_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (A B : ℝ) (R : ℕ) (hR : 1 ≤ R) (a : Fin (2*R+1) → AState X A B)
    (h : walkW (AAnu X k L A0 ν A B) R a ≠ 0) :
    (∀ j, GoodA X k ν (posA (a j)) (grpA (a j))) ∧
    (∀ j : Fin (2*R), JoinedG X (grpA (a j.castSucc)) (grpA (a j.succ))) ∧
    (∀ j : Fin (2*R), ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ))) := by
  have hf (j : Fin (2*R)) :
      (GoodA X k ν (posA (a j.castSucc)) (grpA (a j.castSucc)) ∧
       GoodA X k ν (posA (a j.succ)) (grpA (a j.succ))) ∧
      JoinedG X (grpA (a j.castSucc)) (grpA (a j.succ)) ∧
      ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ)) := by
    have hj := (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)
    change (if (j : ℕ)%2=0 then _ else _) ≠ 0 at hj
    by_cases hp : (j : ℕ)%2=0
    · rw [ite_eq_left hp] at hj
      have hh := AAnu_nonzero X k L A0 ν hν A B _ _ hj
      exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2.1,hh.2.2.2⟩
    · rw [ite_eq_right hp] at hj
      have hh := AAnu_nonzero X k L A0 ν hν A B _ _ (by simpa using hj)
      exact ⟨⟨hh.2.1,hh.1⟩,(APBase496.joined_symm X _ _).mp hh.2.2.1,
        (APBase496.det_swap ν _ _).mp hh.2.2.2⟩
  refine ⟨?_,fun j => (hf j).2.1,fun j => (hf j).2.2⟩
  intro j
  by_cases hj : (j : ℕ) < 2*R
  · let e : Fin (2*R) := ⟨j,hj⟩
    have he : e.castSucc = j := Fin.ext rfl
    simpa [he] using (hf e).1.1
  · let e : Fin (2*R) := ⟨2*R-1,by omega⟩
    have he : e.succ = j := by apply Fin.ext; dsimp [e]; omega
    simpa [he] using (hf e).1.2

end APWalk496
end


-- 原模块 APPairs496
section
namespace APPairs496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APBase496 APGood496 APWalk496

set_option backward.isDefEq.respectTransparency false

lemma node_mem (X : Data) (ν : ℤ) (T : ℝ) (v : Vec × Finset (Site X)) :
    v ∈ nodeSet X ν T ↔ v.1 ∈ boxT T ∧ Cnu ν v.1 ∧ IsG (setup X) v.2 := by
  simp only [nodeSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

lemma closed_mem (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) (p : PathV X R) :
    p ∈ closedPaths X ν T R ↔
      (∀ j, p j ∈ nodeSet X ν T) ∧ (p 0).1 = e1 ∧
        p (Fin.last (2*R)) = p 0 ∧
        ∀ j : Fin (2*R), JoinedG X (p j.castSucc).2 (p j.succ).2 := by
  simp only [closedPaths, Finset.mem_filter, Fintype.mem_piFinset]

noncomputable def pairSet (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :
    Finset (PathV X R × Vec) :=
  ((closedPaths X ν T R) ×ˢ boxPts A B).filter (fun v =>
    Vcond X k ν A B R v.1 ((v.2.1 : ℝ)/A, (v.2.2 : ℝ)/B, (cOf v.2 : ℝ)/v.2.1) ∧
      LineCond X ν R v.1 v.2)

abbrev Pair (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :=
  ↥(pairSet X k ν A B T R)

lemma pair_mem (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ)
    (v : PathV X R × Vec) : v ∈ pairSet X k ν A B T R ↔
    v.1 ∈ closedPaths X ν T R ∧ v.2 ∈ boxPts A B ∧
      Vcond X k ν A B R v.1 ((v.2.1 : ℝ)/A, (v.2.2 : ℝ)/B, (cOf v.2 : ℝ)/v.2.1) ∧
      LineCond X ν R v.1 v.2 := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_product]
  tauto

variable (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ)
  (hA : 0 < A) (hB : 0 < B)
  (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)

include hA hB in
lemma pair_image_box (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    image ν v.1.2 (v.1.1 j).1 ∈ boxPts A B := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  have hu := box_pos hA hv.2.1
  apply (box_mem A B _).mpr
  refine ⟨image_primitive ν v.1.2 _ (box_primitive hv.2.1) hu hn.2.1, ?_⟩
  have hi := (hv.2.2.1 j).1
  rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) v.1.2
    (box_primitive hv.2.1) hu] at hi
  exact hi

noncomputable def pairState (v : Pair X k ν A B T R) (j : Fin (2*R+1)) : AState X A B := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  refine ⟨(⟨image ν v.1.2 (v.1.1 j).1,pair_image_box X k ν A B T R hA hB v j⟩,
    (v.1.1 j).2),hn.2.2,?_⟩
  intro q hq
  exact (image_line X ν hband v.1.2 (v.1.1 j).1 (box_primitive hv.2.1)
    (box_pos hA hv.2.1) hn.2.1.1 q).mpr (hv.2.2.2 j q hq)

lemma pairState_pos (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    posA (pairState X k ν A B T R hA hB hband v j) = image ν v.1.2 (v.1.1 j).1 := rfl

lemma pairState_grp (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    grpA (pairState X k ν A B T R hA hB hband v j) = (v.1.1 j).2 := rfl

lemma pairState_zero (v : Pair X k ν A B T R) :
    posA (pairState X k ν A B T R hA hB hband v 0) = v.1.2 := by
  rw [pairState_pos]
  have hp := (pair_mem X k ν A B T R v.1).mp v.2
  rw [((closed_mem X ν T R _).mp hp.1).2.1, image_e1]

lemma pair_walk (v : Pair X k ν A B T R) :
    pairState X k ν A B T R hA hB hband v ∈ walks (AState X A B) R := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hc := ((closed_mem X ν T R _).mp hv.1).2.2.1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change image ν v.1.2 (v.1.1 (Fin.last (2*R))).1 = image ν v.1.2 (v.1.1 0).1
    rw [hc]
  · change (v.1.1 (Fin.last (2*R))).2 = (v.1.1 0).2
    rw [hc]

lemma pair_inj (hν : ν ≠ 0) :
    Function.Injective (pairState X k ν A B T R hA hB hband) := by
  intro v w he
  have hQ : v.1.2 = w.1.2 := by
    simpa only [pairState_zero X k ν A B T R hA hB hband] using
      congrArg (fun a => posA (a 0)) he
  apply Subtype.ext
  apply Prod.ext
  · funext j
    apply Prod.ext
    · have hv := (pair_mem X k ν A B T R v.1).mp v.2
      apply image_inj ν v.1.2 hν (box_primitive hv.2.1) (box_pos hA hv.2.1)
      have hp := congrArg (fun a => posA (a j)) he
      simp only [pairState_pos] at hp
      rwa [← hQ] at hp
    · exact congrArg (fun a => grpA (a j)) he
  · exact hQ

lemma pair_good (v : Pair X k ν A B T R) (j : Fin (2*R+1)) :
    GoodA X k ν (posA (pairState X k ν A B T R hA hB hband v j))
      (grpA (pairState X k ν A B T R hA hB hband v j)) := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hn := (node_mem X ν T _).mp (((closed_mem X ν T R _).mp hv.1).1 j)
  apply (good_image X k _ ν v.1.2 _ (box_primitive hv.2.1) (box_pos hA hv.2.1) hn.2.1
    (box_pos hA (pair_image_box X k ν A B T R hA hB v j))).mpr
  exact (hv.2.2.1 j).2

lemma pair_weight (L A0 : ℝ) (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y)
    (v : Pair X k ν A B T R) :
    walkW (AAnu X k L A0 ν A B) R (pairState X k ν A B T R hA hB hband v) =
      pathW X k R v.1.1 := by
  have hv := (pair_mem X k ν A B T R v.1).mp v.2
  have hj := ((closed_mem X ν T R _).mp hv.1).2.2.2
  have he (i j : Fin (2*R+1)) (hij : JoinedG X (v.1.1 i).2 (v.1.1 j).2) :
      AAnu X k L A0 ν A B
        (pairState X k ν A B T R hA hB hband v i)
        (pairState X k ν A B T R hA hB hband v j) =
      stepW X k (v.1.1 i).1 (v.1.1 j).1 (v.1.1 i).2 (v.1.1 j).2 := by
    rw [AAnu_entry X k L A0 ν A B _ _
      ⟨pair_good X k ν A B T R hA hB hband v i,pair_good X k ν A B T R hA hB hband v j⟩ hij]
    exact kernel_image X k L A0 ν hν hk hband v.1.2 (box_primitive hv.2.1)
      (box_pos hA hv.2.1) _ _ _ _
  unfold walkW pathW
  apply Finset.prod_congr rfl
  intro j hj'
  by_cases hp : (j : ℕ)%2=0
  · rw [ite_eq_left hp,ite_eq_left hp,he _ _ (hj j)]
  · rw [ite_eq_right hp,ite_eq_right hp,he _ _ ((joined_symm X _ _).mp (hj j))]

end APPairs496
end


-- 原模块 APLift496
section
namespace APLift496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496

set_option backward.isDefEq.respectTransparency false

lemma path_lift (X : Data) (ν : ℤ) (hν : ν ≠ 0) (A B : ℝ) (hA : 0 < A)
    (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hadj : ∀ j : Fin (2*R), ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ))) :
    ∃ z : Fin (2*R+1) → Vec, (∀ j, Cnu ν (z j)) ∧ z 0 = e1 ∧
      ∀ j, image ν (posA (a 0)) (z j) = posA (a j) := by
  let Q := posA (a 0)
  have hp (j : Fin (2*R+1)) : Primitive (posA (a j)) := box_primitive (a j).1.1.2
  have hu : 0 < Q.1 := box_pos hA (a 0).1.1.2
  have hdiv : ∀ n (hn : n < 2*R+1), ν ∣ Count.det Q (posA (a ⟨n,hn⟩)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have he : Count.det Q (posA (a ⟨0,hn⟩)) = 0 := by dsimp [Q, Count.det]; ring
      rw [he]
      exact dvd_zero ν
    | succ n ih =>
      intro hn
      let e : Fin (2*R) := ⟨n,by omega⟩
      exact det_trans ν Q (posA (a e.castSucc)) (posA (a e.succ))
        (hp e.castSucc) (ih (by omega)) (hadj e)
  have hex (j : Fin (2*R+1)) : ∃ z : Vec, Cnu ν z ∧ image ν Q z = posA (a j) := by
    exact APGeometry496.image_onto ν Q.1 (cOf Q) Q.2 (dRoot Q)
      (canonical Q (hp 0) hu).2.2 (posA (a j)) (hp j) (hdiv j j.2)
  choose z hz he using hex
  refine ⟨z,hz,?_,he⟩
  apply image_inj ν Q hν (hp 0) hu
  rw [he 0,image_e1]

lemma lifted_tests (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hgood : ∀ j, GoodA X k ν (posA (a j)) (grpA (a j)))
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (z : Fin (2*R+1) → Vec) (hz : ∀ j, Cnu ν (z j))
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j)) :
    Vcond X k ν A B R (fun j => (z j,grpA (a j)))
      (((posA (a 0)).1 : ℝ)/A, ((posA (a 0)).2 : ℝ)/B,
        (cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) ∧
      LineCond X ν R (fun j => (z j,grpA (a j))) (posA (a 0)) := by
  have hQ := box_primitive (a 0).1.1.2
  have hu := box_pos hA (a 0).1.1.2
  constructor
  · intro j
    constructor
    · dsimp only
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) (posA (a 0)) hQ hu (z j),he j]
      exact ((box_mem A B _).mp (a j).1.1.2).2
    · apply (good_image X k (grpA (a j)) ν (posA (a 0)) (z j) hQ hu (hz j)
        (by rw [he j]; exact box_pos hA (a j).1.1.2)).mp
      rw [he j]
      exact hgood j
  · intro j q hq
    apply (image_line X ν hband (posA (a 0)) (z j) hQ hu (hz j).1 q).mp
    rw [he j]
    exact (a j).2.2 q hq

lemma lift_entry (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B : ℝ) (hA : 0 < A)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hgood : ∀ j, GoodA X k ν (posA (a j)) (grpA (a j)))
    (z : Fin (2*R+1) → Vec)
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j))
    (i j : Fin (2*R+1)) (hj : JoinedG X (grpA (a i)) (grpA (a j))) :
    AAnu X k L A0 ν A B (a i) (a j) =
      stepW X k (z i) (z j) (grpA (a i)) (grpA (a j)) := by
  rw [AAnu_entry X k L A0 ν A B _ _ ⟨hgood i,hgood j⟩ hj,← he i,← he j]
  exact kernel_image X k L A0 ν hν hk hband (posA (a 0))
    (box_primitive (a 0).1.1.2) (box_pos hA (a 0).1.1.2) _ _ _ _

lemma step_env (X : Data) (k : Kern) (z z' : Vec) (G H : Finset (Site X))
    (h : stepW X k z z' G H ≠ 0) :
    env k z z' (DprodG X G H) (aprodG X G H) (bprodG X G H) ≠ 0 := by
  intro he
  apply h
  simp [stepW, Psi, he]

end APLift496
end


-- 原模块 APBound496
section
namespace APBound496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APLift496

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

noncomputable def extendVec {n : ℕ} (z : Fin (n+1) → Vec) (j : ℕ) : Vec :=
  z ⟨min j n,by omega⟩

noncomputable def extendStep {n : ℕ} (a : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then a ⟨j,h⟩ else 0

lemma extendVec_at {n : ℕ} (z : Fin (n+1) → Vec) (j : Fin (n+1)) :
    extendVec z j = z j := by
  unfold extendVec
  congr 1
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

lemma lift_bound (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R)
    (a : Fin (2*R+1) → AState X A B)
    (haw : walkW (AAnu X k L A0 ν A B) R a ≠ 0)
    (z : Fin (2*R+1) → Vec) (hz : ∀ j, Cnu ν (z j)) (hz0 : z 0 = e1)
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j)) :
    ∀ j, z j ∈ boxT T := by
  have hn := walk_nonzero X k L A0 ν hν A B R hR a haw
  have hV := (lifted_tests X k ν A B hA hB R a hn.1 hband z hz he).1
  have hex (j : Fin (2*R)) : ∃ Dd aa bb : ℕ,
      env k (z j.castSucc) (z j.succ) Dd aa bb ≠ 0 ∨
      env k (z j.succ) (z j.castSucc) Dd aa bb ≠ 0 := by
    have hf := (Finset.prod_ne_zero_iff.mp haw) j (Finset.mem_univ j)
    change (if (j : ℕ)%2=0 then _ else _) ≠ 0 at hf
    by_cases hj : (j : ℕ)%2=0
    · rw [ite_eq_left hj,lift_entry X k L A0 ν hν hk A B hA hband R a hn.1 z he
        j.castSucc j.succ (hn.2.1 j)] at hf
      exact ⟨_,_,_,Or.inl (step_env X k _ _ _ _ hf)⟩
    · rw [ite_eq_right hj,lift_entry X k L A0 ν hν hk A B hA hband R a hn.1 z he
        j.succ j.castSucc ((joined_symm X _ _).mp (hn.2.1 j))] at hf
      have hs : stepW X k (z j.succ) (z j.castSucc) (grpA (a j.succ)) (grpA (a j.castSucc)) ≠ 0 :=
        by simpa using hf
      exact ⟨_,_,_,Or.inr (step_env X k _ _ _ _ hs)⟩
  choose Dd aa bb henv using hex
  have hr := root_ranges A B hA (posA (a 0)) (a 0).1.1.2
  have hb := hbound (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
    ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (2*R) (extendVec z)
    (extendStep Dd) (extendStep aa) (extendStep bb) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    (by omega) le_rfl (by simpa [extendVec] using hz0)
  have hfirst : ∀ n ≤ 2*R,
      A ≤ (gEr ν A B (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
        ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (extendVec z n)).1 ∧
      (gEr ν A B (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
        ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (extendVec z n)).1 ≤ 16*A := by
    intro n hn'
    have hv := (hV ⟨n,by omega⟩).1
    simpa only [extendVec, Nat.min_eq_left hn'] using ⟨hv.1,hv.2.1⟩
  have hsteps : ∀ n < 2*R,
      env k (extendVec z n) (extendVec z (n+1)) (extendStep Dd n) (extendStep aa n) (extendStep bb n) ≠ 0 ∨
      env k (extendVec z (n+1)) (extendVec z n) (extendStep Dd n) (extendStep aa n) (extendStep bb n) ≠ 0 := by
    intro n hn'
    simpa [extendVec, extendStep, hn', Nat.min_eq_left (Nat.le_of_lt hn'),
      Nat.min_eq_left (Nat.succ_le_of_lt hn'),Fin.castSucc_mk,Fin.succ_mk] using henv ⟨n,hn'⟩
  have hbounds := hb hfirst hsteps
  intro j
  apply boxT_of_abs T
  simpa only [extendVec_at z j] using hbounds j (by omega)

end APBound496
end


-- 原模块 APInverse496
section
namespace APInverse496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APLift496 APBound496
set_option backward.isDefEq.respectTransparency false

lemma covers_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R)
    (a : Fin (2*R+1) → AState X A B) (ha : a ∈ walks (AState X A B) R)
    (haw : walkW (AAnu X k L A0 ν A B) R a ≠ 0) :
    ∃ v : Pair X k ν A B T R, pairState X k ν A B T R hA hB hband v = a := by
  have hn := walk_nonzero X k L A0 ν hν A B R hR a haw
  obtain ⟨z,hz,hz0,he⟩ := path_lift X ν hν A B hA R a hn.2.2
  have hbox := lift_bound X k L A0 ν hν hk A B T hA hB hband R hR hbound a haw z hz hz0 he
  have ht := lifted_tests X k ν A B hA hB R a hn.1 hband z hz he
  have ha' := (Finset.mem_filter.mp ha).2
  let p : PathV X R := fun j => (z j,grpA (a j))
  have hp : p ∈ closedPaths X ν T R := by
    apply (closed_mem X ν T R p).mpr
    refine ⟨?_,hz0,?_,hn.2.1⟩
    · intro j
      exact (node_mem X ν T (p j)).mpr ⟨hbox j,hz j,(a j).2.1⟩
    · apply Prod.ext
      · apply image_inj ν (posA (a 0)) hν (box_primitive (a 0).1.1.2)
          (box_pos hA (a 0).1.1.2)
        change image ν (posA (a 0)) (z (Fin.last (2*R))) = image ν (posA (a 0)) (z 0)
        rw [he,he,ha']
      · exact congrArg grpA ha'
  let v : Pair X k ν A B T R :=
    ⟨(p,posA (a 0)),(pair_mem X k ν A B T R _).mpr ⟨hp,(a 0).1.1.2,ht⟩⟩
  refine ⟨v,?_⟩
  funext j
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact he j
  · rfl

lemma pair_sum_walks (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R) :
    (∑ v : Pair X k ν A B T R, pathW X k R v.1.1) =
      ∑ a ∈ walks (AState X A B) R, walkW (AAnu X k L A0 ν A B) R a := by
  apply Finset.sum_bij_ne_zero
    (fun v _ _ => pairState X k ν A B T R hA hB hband v)
  · intro v hv hne
    exact pair_walk X k ν A B T R hA hB hband v
  · intro v hv hv' w hw hw' he
    exact pair_inj X k ν A B T R hA hB hband hν he
  · intro a ha haw
    obtain ⟨v,hv⟩ := covers_nonzero X k L A0 ν hν hk A B T hA hB hband R hR hbound a ha haw
    refine ⟨v,Finset.mem_univ _,?_,hv⟩
    rw [← pair_weight X k ν A B T R hA hB hband L A0 hν hk v,hv]
    exact haw
  · intro v hv hv'
    exact (pair_weight X k ν A B T R hA hB hband L A0 hν hk v).symm

lemma pair_sum_counts (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) :
    (∑ v : Pair X k ν A B T R, pathW X k R v.1.1) =
      ∑ p ∈ closedPaths X ν T R, pathW X k R p * (Ncount X k ν A B R p : ℂ) := by
  change (∑ v : ↥(pairSet X k ν A B T R),
    (fun t : PathV X R × Vec => pathW X k R t.1) (v : PathV X R × Vec)) = _
  have hc := Finset.sum_coe_sort (pairSet X k ν A B T R)
    (fun v : PathV X R × Vec => pathW X k R v.1)
  rw [hc]
  unfold pairSet
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  change (∑ Q ∈ boxPts A B, if
    Vcond X k ν A B R p ((Q.1 : ℝ)/A, (Q.2 : ℝ)/B, (cOf Q : ℝ)/Q.1) ∧ LineCond X ν R p Q
    then pathW X k R p else 0) = _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp only [Ncount,mul_comm]

end APInverse496
end
