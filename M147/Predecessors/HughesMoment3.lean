module

public import Predecessors.HughesDefs
public import Predecessors.HughesMoment1
public import Predecessors.HughesMoment2

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- 原模块 AuditCompose
section
/-!
Outside audit of Dirty, part 2: the two stages composed for the paper's data.

Core proved `Reg.Root` for an abstract `Setup`: `|M_R| ≤ (∑_{St,I} c_{St,I})^{2R}` for any bounds
`c_{St,I}` of `M_{KR}^{St,I}`, given `LinesAgree`, `JoinedSupport`, `V_i ≥ 0` and `∑ ν ≤ 1`. Dirty
built the paper's instance `Dirty.setup X` and proved (eq:dirtynorm) for `(St,I) ≠ (∅,∅)`. Here the four
hypotheses of `Root` are discharged for `Dirty.setup X` and the paper's matrix
`AAAof (setup X) (Good X k) (kPsi X k)`, from the definitions alone, and `Root` is fed with (eq:dirtynorm).

What remains assumed is named: the bound for `(St,I) = (∅,∅)` (`hclean`: lem:clean, in the lifted basis
in which its proof works, lines 741-745), the comparison bounds of lem:dirty for nonempty masks
(`hcompF`, `hcompBk`, line 810), and the analytic facts already in `DirtyNorm`.
-/

open Reg Count Dirty

namespace AuditCompose

/-- A primitive vector is not `0` modulo a prime. -/
lemma prim_mod (p : ℕ) [Fact p.Prime] (z : Vec) (hz : Primitive z) :
    ¬ (((z.1 : ℤ) : ZMod p) = 0 ∧ ((z.2 : ℤ) : ZMod p) = 0) := by
  rintro ⟨h1, h2⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  have hg : (p : ℤ) ∣ (Int.gcd z.1 z.2 : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [hz] at hg
  have : (p : ℤ) ∣ 1 := by exact_mod_cast hg
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

/-- Line 701: `p ∣ det(z,z')` forces `[z]_p = [z']_p` for primitive `z, z'`, in the chart of `lineP`. -/
lemma lineP_eq (p : ℕ) [hp : Fact p.Prime] (z z' : Vec) (hz : Primitive z) (hz' : Primitive z')
    (hd : (p : ℤ) ∣ det z z') : lineP p z = lineP p z' := by
  have h0 : ((det z z' : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  simp only [det, Int.cast_sub, Int.cast_mul] at h0
  have nz := prim_mod p z hz
  have nz' := prim_mod p z' hz'
  unfold lineP
  set a : ZMod p := ((z.1 : ℤ) : ZMod p)
  set b : ZMod p := ((z.2 : ℤ) : ZMod p)
  set a' : ZMod p := ((z'.1 : ℤ) : ZMod p)
  set b' : ZMod p := ((z'.2 : ℤ) : ZMod p)
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => nz ⟨ha, hb⟩
    have hb' : b' = 0 := by
      rw [hb, zero_mul, sub_zero] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha
    simp [hb, hb']
  · have hb' : b' ≠ 0 := by
      intro hb'
      rw [hb', mul_zero, zero_sub, neg_eq_zero] at h0
      exact nz' ⟨(mul_eq_zero.1 h0).resolve_left hb, hb'⟩
    simp only [hb, hb', ite_false, Option.some.injEq]
    field_simp
    linear_combination h0

variable (X : Data) (k : Kern)

/-- The paper's matrix (eq:A) with the kernel (eq:kernel) and the goodness of line 655. -/
noncomputable abbrev AAA : Matrix (State (setup X)) (State (setup X)) ℂ :=
  AAAof (setup X) (Good X k) (kPsi X k)

lemma site_prime (q : (setup X).S) : (val (X := X) q).Prime :=
  (Finset.mem_filter.1 q.2.2).2

lemma joinedSupport : JoinedSupport (setup X) (AAA X k) := by
  intro s t h
  simp only [AAA, AAAof] at h
  split_ifs at h with hc
  · exact hc.1
  · exact absurd rfl h

lemma linesAgree : LinesAgree (setup X) (AAA X k) := by
  intro s t h p hp
  simp only [AAA, AAAof] at h
  split_ifs at h with hc
  · have hk : kPsi X k s t ≠ 0 := right_ne_zero_of_mul h
    have henv : env k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t) ≠ 0 := by
      intro he
      apply hk
      simp only [kPsi, Psi, he, Complex.ofReal_zero, zero_mul]
    have hD : ((Dprod X s t : ℕ) : ℤ) ∣ det (pos s).1 (pos t).1 := by
      by_contra hn
      exact henv (by simp only [env, hn, ite_false])
    have hpD : val (X := X) p ∣ Dprod X s t := Finset.dvd_prod_of_mem _ hp
    exact @lineP_eq _ ⟨site_prime X p⟩ _ _ (X.Zz.primitive _ (pos s).2) (X.Zz.primitive _ (pos t).2)
      (dvd_trans (by exact_mod_cast hpD) hD)
  · exact absurd rfl h

lemma vNonneg : ∀ i, 0 ≤ (setup X).V i := fun i =>
  Finset.sum_nonneg (fun p _ => by positivity)

lemma n_eq (q : Site X) : (n (setup X) q : ℝ) = val (X := X) q + 1 := by
  haveI : NeZero q.2.1 := ⟨(site_prime X q).ne_zero⟩
  have : n (setup X) q = val (X := X) q + 1 := by
    refine (@Nat.card_eq_fintype_card _ ((setup X).fL q)).symm.trans ?_
    change Nat.card (Option (ZMod q.2.1)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
    rfl
  exact_mod_cast this

lemma band_sum (i : Fin X.K) (g : ℕ → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), g (val (X := X) q) =
      ∑ p ∈ P X i, g p := by
  refine Finset.sum_bij (fun q _ => val (X := X) q) ?_ ?_ ?_ ?_
  · rintro ⟨j, p, hp⟩ hq
    have hq' : j = i := (Finset.mem_filter.1 hq).2
    subst hq'
    exact hp
  · intro q₁ hq₁ q₂ hq₂ he
    have h1 : q₁.1 = i := (Finset.mem_filter.1 hq₁).2
    have h2 : q₂.1 = i := (Finset.mem_filter.1 hq₂).2
    obtain ⟨i₁, p₁, hp₁⟩ := q₁
    obtain ⟨i₂, p₂, hp₂⟩ := q₂
    simp only at h1 h2 he
    subst h1 h2
    simp only [val] at he
    subst he
    rfl
  · intro p hp
    exact ⟨⟨i, p, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro q _
    rfl

lemma nuSum' (i : Fin X.K) :
    ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), nu (setup X) q ≤ 1 := by
  have hV0 : 0 ≤ Vb X i := Finset.sum_nonneg (fun p _ => by positivity)
  have hterm : ∀ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i),
      nu (setup X) q ≤ (Vb X i)⁻¹ * (1 / (val (X := X) q : ℝ)) := by
    intro q hq
    have hb : q.1 = i := (Finset.mem_filter.1 hq).2
    have hpos : (0 : ℝ) < val (X := X) q := by exact_mod_cast (site_prime X q).pos
    unfold nu
    rw [n_eq X q]
    change (Vb X q.1 * ((val (X := X) q : ℝ) + 1))⁻¹ ≤ _
    rw [hb]
    rcases hV0.lt_or_eq with hV | hV
    · rw [mul_inv, one_div]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (by linarith)) (inv_nonneg.2 hV.le)
    · rw [← hV]
      simp
  calc ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), nu (setup X) q
      ≤ ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i),
          (Vb X i)⁻¹ * (1 / (val (X := X) q : ℝ)) := Finset.sum_le_sum hterm
    _ = (Vb X i)⁻¹ * Vb X i := by
        rw [← Finset.mul_sum, band_sum X i (fun p => 1 / (p : ℝ))]
        rfl
    _ ≤ 1 := by
        rcases hV0.lt_or_eq with hV | hV
        · rw [inv_mul_cancel₀ hV.ne']
        · rw [← hV]
          simp

lemma nuSum : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p ≤ 1 :=
  fun i => nuSum' X i

/-- The constant of (eq:dirtynorm) at `B = KR`, as `DirtyNorm` states it. -/
noncomputable def Cdirty (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (R : ℕ) : ℝ :=
  (16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) + 16 * (2 * Ct + 1) * Cc + Cx) *
    (Real.sqrt (((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
        ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
      ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))))

lemma sum_masks {K : ℕ} (x y : ℝ) :
    (∑ St : Finset (Fin K), ∑ I : Finset (Fin K), (if St = ∅ ∧ I = ∅ then x else y)) =
      x + ((2 ^ K) ^ 2 - 1) * y := by
  have key : ∀ c : ℝ,
      (∑ St : Finset (Fin K), ∑ I : Finset (Fin K), if St = ∅ ∧ I = ∅ then c else 0) = c := by
    intro c
    rw [Fintype.sum_eq_single (∅ : Finset (Fin K))
        (fun St hS => Finset.sum_eq_zero (fun I _ => by simp [hS])),
      Fintype.sum_eq_single (∅ : Finset (Fin K)) (fun I hI => by simp [hI])]
    simp
  have h : ∀ St I : Finset (Fin K), (if St = ∅ ∧ I = ∅ then x else y) =
      y + (if St = ∅ ∧ I = ∅ then x - y else 0) := by
    intro St I
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, key, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Theorem thm:moment with explicit constants, for the paper's data, conditional on lem:clean and
on the comparison bounds of lem:dirty for nonempty masks.** -/
theorem moment_bound (f v0 ηm ψm L A0 Cc Ct Cx cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct) (hCx : 0 ≤ Cx)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hcompF : ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) (X.K * R),
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) t ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hcompBk : ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) (X.K * R),
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) s ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hclean : IsBound (MB (setup X) (AAA X k) ∅ ∅ (X.K * R)) cClean) :
    ‖moment (setup X) (AAA X k) R‖ ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) * Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R) ^ (2 * R) := by
  have hdirty := AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct Cx (Good X k) hBand hv0 hV hf hw hη hψ
    (fun s hs => hs.2) hY hL hCt hCx hcc hct (X.K * R) hB heps hcompF hcompBk
  have hroot := AuditT23.root (setup X) (AAA X k) (linesAgree X k) (joinedSupport X k) (vNonneg X)
    (nuSum X) R (fun St I => if St = ∅ ∧ I = ∅ then cClean else Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R)
    (by
      intro St I
      by_cases h : St = ∅ ∧ I = ∅
      · rw [ite_eq_left h, h.1, h.2]
        exact hclean
      · rw [ite_eq_right h]
        exact hdirty St I h)
  rwa [sum_masks] at hroot

end AuditCompose
end


-- 原模块 BoxDefs
section
/-!
Frozen definitions for B1 (the paper lines 650, 655, 749-756).
The four imported stage files are byte-identical to Dirty.
Integer lattice parameters are ordered (ell,h). Integer position and box
coordinates retain Count.Vec's order (first coordinate,second coordinate).
Euclidean length is written explicitly, avoiding the product sup norm.
This file contains definitions and closed pin statements, not their proofs.
-/

namespace Box

abbrev Mat : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- Matrix multiplication on the paper's integer-vector carrier. -/
def act (B : Mat) (k : Count.Vec) : Count.Vec :=
  (B 0 0 * k.1 + B 0 1 * k.2, B 1 0 * k.1 + B 1 1 * k.2)

/-- The real alpha in line 753, using the chosen real lift, not a quotient. -/
noncomputable def alpha (X : Dirty.Data) (z : X.Zz.Pos) (D : ℕ) : ℝ :=
  (D : ℝ) * Count.r_z X.W z

/-- Exactly the clause of Dirty.Test1 for one fixed omission product D. -/
def FirstTest (X : Dirty.Data) (z : X.Zz.Pos) (D : ℕ) (Y : ℝ) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → (ell : ℝ) ≤ Y ^ (0.2 : ℝ) →
    Y ^ (-0.7 : ℝ) < Dirty.dZ ((ell : ℝ) * D * Count.r_z X.W z)

/-- The lattice parametrization; v.1 is ell and v.2 is h. -/
noncomputable def latticePoint (Y a : ℝ) (v : Count.Vec) : ℝ × ℝ :=
  ((v.1 : ℝ) / Y, (v.2 : ℝ) + (v.1 : ℝ) * a)

/-- Euclidean length of the lattice vector, NOT the norm on the product type. -/
noncomputable def latticeLength (Y a : ℝ) (v : Count.Vec) : ℝ :=
  Real.sqrt ((latticePoint Y a v).1 ^ 2 + (latticePoint Y a v).2 ^ 2)

/-- An attained shortest nonzero vector, with both bounds from line 753. -/
def LatticeFacts (Y a : ℝ) : Prop :=
  ∃ v : Count.Vec, v ≠ (0, 0) ∧
    (∀ u : Count.Vec, u ≠ (0, 0) → latticeLength Y a v ≤ latticeLength Y a u) ∧
    Y ^ (-0.8 : ℝ) ≤ latticeLength Y a v ∧
    latticeLength Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))

/-- An explicit constant uniform in every datum except the support constant Ct. -/
noncomputable def boxConstant (Ct : ℝ) : ℝ := 4 * (Ct + 16) ^ 2

/-- The position set to be covered. Division is integer division, and its
divisibility precondition is included. The absolute value is then real. -/
def InStrip (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ)
    (z : Count.Vec) : Prop :=
  z ∈ X.Zz.points ∧ (D : ℤ) ∣ Count.det zStar.val z ∧
    |((Count.det zStar.val z / (D : ℤ) : ℤ) : ℝ)| ≤ Ct * Y

/-- One basis and one box are chosen before all the positions. The common
orientation sign epsilon is also chosen before all positions and coordinates.
The lower bounds 1 <= A,B make lattice-point counting convenient for B2. -/
def BoxExists (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ) : Prop :=
  ∃ (B : Mat) (A A' : ℝ) (epsilon : ℤ),
    (epsilon = 1 ∨ epsilon = -1) ∧ B.det = epsilon * (D : ℤ) ∧
    1 ≤ A ∧ 1 ≤ A' ∧
    A * A' ≤ boxConstant Ct * Y ∧
    A ≤ boxConstant Ct * Y ^ (0.8 : ℝ) ∧
    A' ≤ boxConstant Ct * Y ^ (0.8 : ℝ) ∧
    (∀ z : Count.Vec, InStrip X zStar D Y Ct z →
      ∃ k : Count.Vec, z = act B k ∧ |(k.1 : ℝ)| ≤ A ∧ |(k.2 : ℝ)| ≤ A') ∧
    (∀ k l : Count.Vec,
      Count.det (act B k) (act B l) = epsilon * (D : ℤ) * Count.det k l ∧
      Count.det (act B k) (act B l) / (D : ℤ) = epsilon * Count.det k l)

/-- The concrete non-vacuity position set. -/
def fixturePoints : Finset Count.Vec := {Count.e1, (1, 2)}

/-- Negative determinant pins the common orientation sign. -/
def fixtureMatrix : Mat := !![-1, 0; 10, 2]

/-- Only Y and d0 matter for the first test. -/
def fixtureKern : Dirty.Kern where
  Y := 1024
  d0 := 2
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun _ => 0

/-- Closed arithmetic controls: coordinate order, Euclidean norm, determinant
orientation, integer quotient and the zero-distance control for FirstTest. -/
def DefsPins : Prop :=
  latticePoint 1024 ((1 : ℝ) / 5) (5, -1) = ((5 : ℝ) / 1024, 0) ∧
  latticeLength 1 0 (3, 4) = 5 ∧
  latticeLength 1024 ((1 : ℝ) / 5) (5, -1) = (5 : ℝ) / 1024 ∧
  boxConstant 0 = 1024 ∧ boxConstant 1 = 1156 ∧
  fixtureMatrix.det = -2 ∧
  act fixtureMatrix (-1, 5) = Count.e1 ∧
  act fixtureMatrix (-1, 6) = (1, 2) ∧
  Count.det (-1, 5) (-1, 6) = -1 ∧
  Count.det (act fixtureMatrix (-1, 5)) (act fixtureMatrix (-1, 6)) / (2 : ℤ) = 1 ∧
  Dirty.dZ ((1 : ℝ) / 5) = (1 : ℝ) / 5 ∧
  Dirty.dZ ((3 : ℝ) / 5) = (2 : ℝ) / 5 ∧
  Dirty.dZ (5 * ((1 : ℝ) / 5)) = 0 ∧ fixturePoints.card = 2 ∧
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos),
    zStar.val = Count.e1 → X.Zz.points = fixturePoints →
      InStrip X zStar 2 1024 1 Count.e1 ∧
      InStrip X zStar 2 1024 1 (1, 2) ∧
      ¬ InStrip X zStar 3 1024 1 (1, 2) ∧
      ¬ InStrip X zStar 2 1024 0 (1, 2) ∧
      ¬ InStrip X zStar 2 1024 1 (1, 4))

end Box
end


-- 原模块 BoxB1
section
/-! B1 root, the paper lines 749-756, in the every-Y>=1 target form.
The second conjunct exposes the precise Dirty.Test1/IsOmission interface for B2.
No shortest-vector or reduced-basis assertion is assumed as a hypothesis.
-/
namespace Box

def B1 : Prop :=
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (Y Ct : ℝ) (D : ℕ),
    1 ≤ Y → 0 ≤ Ct → 1 ≤ D → FirstTest X zStar D Y →
      LatticeFacts Y (alpha X zStar D) ∧ BoxExists X zStar D Y Ct) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (s : Reg.State (Dirty.setup X))
      (Ct : ℝ) (D : ℕ),
    1 ≤ k.Y → 0 ≤ Ct → 1 ≤ D →
    Dirty.Test1 X k s → Dirty.IsOmission X (Reg.grp s) D →
    k.d0 ≤ (D : ℝ) → (D : ℝ) < 2 * k.d0 →
      LatticeFacts k.Y (alpha X (Reg.pos s) D) ∧
      BoxExists X (Reg.pos s) D k.Y Ct)

end Box
end


-- 原模块 BoxB1Algebra
section
namespace BoxPieces

/-- Columns are D times the chosen companion and the distinguished position. -/
def baseMatrix (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) : Box.Mat :=
  !![(D : ℤ) * (Count.w_z X.W zStar).1, zStar.val.1;
     (D : ℤ) * (Count.w_z X.W zStar).2, zStar.val.2]

/-- Exact determinant and integer quotient, including either orientation. -/
def DetIdentity : Prop :=
  ∀ (B : Box.Mat) (D : ℕ) (eps : ℤ), 1 ≤ D → B.det = eps * (D : ℤ) →
    ∀ k l : Count.Vec,
      Count.det (Box.act B k) (Box.act B l) = eps * (D : ℤ) * Count.det k l ∧
      Count.det (Box.act B k) (Box.act B l) / (D : ℤ) = eps * Count.det k l

/-- All points of the original strip enter the scalar lattice rectangle. -/
def StripTransport : Prop :=
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ),
    (baseMatrix X zStar D).det = -(D : ℤ)) ∧
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y Ct : ℝ),
    1 ≤ Y → ∀ z : Count.Vec, Box.InStrip X zStar D Y Ct z →
      ∃ u : Count.Vec, z = Box.act (baseMatrix X zStar D) u ∧
        |(Box.latticePoint Y (Box.alpha X zStar D) u).1| ≤ Ct ∧
        (1 : ℝ) / 16 ≤ (Box.latticePoint Y (Box.alpha X zStar D) u).2 ∧
        (Box.latticePoint Y (Box.alpha X zStar D) u).2 ≤ 16)

end BoxPieces
end


-- 原模块 L2Defs
section
/-!
Frozen generic 2D lattice box for B1 of Box (the paper 753), Mathlib only.
Lattice Lam(Y,a) = {(l/Y, h + l*a) : l h : ℤ}, parametrized by v = (l,h) : ℤ × ℤ.
* `Q Y a v` is the squared EUCLIDEAN length and `len Y a v = sqrt (Q Y a v)`; `len` has the
 same body as `Box.latticeLength` (BoxDefs), so the two agree by `rfl`.
* `det z w = z.1*w.2 - z.2*w.1` has the same body as `Count.det` (CountDefs).
* `Test Y a` is the body of `Box.FirstTest` with alpha = a, and `Dirty.dZ x = |x - round x|`
 unfolded; FirstTest X z D Y gives Test Y (Box.alpha X z D) after `mul_assoc`.
This file contains definitions and statements only, no proofs.
-/

namespace L2

noncomputable def Q (Y a : ℝ) (v : ℤ × ℤ) : ℝ :=
  ((v.1 : ℝ) / Y) ^ 2 + ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2

noncomputable def len (Y a : ℝ) (v : ℤ × ℤ) : ℝ := Real.sqrt (Q Y a v)

def det (z w : ℤ × ℤ) : ℤ := z.1 * w.2 - z.2 * w.1

def Test (Y a : ℝ) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → (ell : ℝ) ≤ Y ^ (0.2 : ℝ) →
    Y ^ (-0.7 : ℝ) < |(ell : ℝ) * a - round ((ell : ℝ) * a)|

/-- Closed pins: Euclidean (not sup) length, coordinate order, determinant orientation,
and the test rejecting a = 0. -/
def Pins : Prop :=
  len 1 0 (3, 4) = 5 ∧ len 1024 ((1 : ℝ) / 5) (5, -1) = (5 : ℝ) / 1024 ∧
  det (1, 0) (0, 1) = 1 ∧ det (1, 1) (2, 1) = -1 ∧ ¬ Test 1024 0

/-- (G1) attained shortest vector with Y^-0.8 <= lambda <= 2 Y^-1/2 under the test;
(G2+G3) one unimodular basis (b1,b2) and half-widths A, A' >= 1, chosen before v, with
A*A' <= 4(Ct+16)^2 Y and A, A' <= 4(Ct+16)^2 Y^0.8, such that every parameter v in the
strip |l| <= Ct*Y, |h + l*a| <= 16 is k1*b1 + k2*b2 with |k1| <= A and |k2| <= A'. -/
def Box2D : Prop :=
  ∀ (Y a Ct : ℝ), 1 ≤ Y → 0 ≤ Ct → Test Y a →
    (∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ (∀ u : ℤ × ℤ, u ≠ (0, 0) → len Y a v ≤ len Y a u) ∧
        Y ^ (-0.8 : ℝ) ≤ len Y a v ∧ len Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))) ∧
    ∃ (b1 b2 : ℤ × ℤ) (A A' : ℝ), det b1 b2 = 1 ∧ 1 ≤ A ∧ 1 ≤ A' ∧
      A * A' ≤ 4 * (Ct + 16) ^ 2 * Y ∧
      A ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧ A' ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧
      ∀ v : ℤ × ℤ, |(v.1 : ℝ)| ≤ Ct * Y → |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16 →
        ∃ k1 k2 : ℤ, v = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) ∧
          |(k1 : ℝ)| ≤ A ∧ |(k2 : ℝ)| ≤ A'

def Main : Prop := Pins ∧ Box2D

end L2
end


-- 原模块 BoxRootL2
section
/-!
Prototype B1 root assembly (Box, n9) from three pieces:
* BoxPieces.DetIdentity (n31, BoxB1Algebra.lean)
* BoxPieces.StripTransport (BoxB1Algebra.lean; node not yet located)
* L2.Main (n35, L2Defs.lean; generic lattice box)
No proof of any piece is used here; they are hypotheses.
-/

namespace BoxRootL2

theorem firstTest_to_L2 (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y : ℝ)
    (h : Box.FirstTest X zStar D Y) : L2.Test Y (Box.alpha X zStar D) := by
  intro ell h1 h2
  have := h ell h1 h2
  unfold Dirty.dZ at this
  unfold Box.alpha
  rwa [← mul_assoc]

/-- The integer matrix with columns b1, b2. -/
def colMat (b1 b2 : ℤ × ℤ) : Box.Mat := !![b1.1, b2.1; b1.2, b2.2]

lemma act_mul (M N : Box.Mat) (k : Count.Vec) :
    Box.act (M * N) k = Box.act M (Box.act N k) := by
  simp only [Box.act, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

lemma act_colMat (b1 b2 : ℤ × ℤ) (k1 k2 : ℤ) :
    Box.act (colMat b1 b2) (k1, k2) = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) := by
  have e : Box.act (colMat b1 b2) (k1, k2) =
      (b1.1 * k1 + b2.1 * k2, b1.2 * k1 + b2.2 * k2) := rfl
  rw [e, Prod.mk.injEq]; constructor <;> ring

lemma det_colMat (b1 b2 : ℤ × ℤ) : (colMat b1 b2).det = L2.det b1 b2 := by
  unfold colMat; rw [Matrix.det_fin_two_of]; unfold L2.det; ring

theorem first (h1 : BoxPieces.DetIdentity) (h2 : BoxPieces.StripTransport) (h3 : L2.Main)
    (X : Dirty.Data) (zStar : X.Zz.Pos) (Y Ct : ℝ) (D : ℕ)
    (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (hD : 1 ≤ D) (hFT : Box.FirstTest X zStar D Y) :
    Box.LatticeFacts Y (Box.alpha X zStar D) ∧ Box.BoxExists X zStar D Y Ct := by
  have ht := firstTest_to_L2 X zStar D Y hFT
  obtain ⟨hLF, b1, b2, A, A', hdet, hA1, hA'1, hAA, hA8, hA'8, hcov⟩ :=
    h3.2 Y (Box.alpha X zStar D) Ct hY hCt ht
  refine ⟨hLF, ?_⟩
  have hY0 : (0 : ℝ) < Y := by linarith
  set B : Box.Mat := BoxPieces.baseMatrix X zStar D * colMat b1 b2 with hB
  have hdetB : B.det = (-1) * (D : ℤ) := by
    rw [hB, Matrix.det_mul, h2.1 X zStar D, det_colMat, hdet]; ring
  unfold Box.BoxExists
  refine ⟨B, A, A', -1, Or.inr rfl, hdetB, hA1, hA'1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Box.boxConstant; exact hAA
  · unfold Box.boxConstant; exact hA8
  · unfold Box.boxConstant; exact hA'8
  · intro z hz
    obtain ⟨u, hzu, hu1, hu2, hu3⟩ := h2.2 X zStar D Y Ct hY z hz
    have hl : |(u.1 : ℝ)| ≤ Ct * Y := by
      simp only [Box.latticePoint] at hu1
      rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hu1; exact hu1
    have hh : |(u.2 : ℝ) + (u.1 : ℝ) * Box.alpha X zStar D| ≤ 16 := by
      simp only [Box.latticePoint] at hu2 hu3
      rw [abs_le]; constructor <;> linarith
    obtain ⟨k1, k2, hk, hk1, hk2⟩ := hcov u hl hh
    refine ⟨(k1, k2), ?_, hk1, hk2⟩
    rw [hzu, hB, act_mul, act_colMat, ← hk]
  · intro k l
    exact h1 B D (-1) hD hdetB k l

theorem root (h1 : BoxPieces.DetIdentity) (h2 : BoxPieces.StripTransport) (h3 : L2.Main) :
    Box.B1 := by
  unfold Box.B1
  refine ⟨fun X zStar Y Ct D hY hCt hD hFT => first h1 h2 h3 X zStar Y Ct D hY hCt hD hFT, ?_⟩
  intro X k s Ct D hY hCt hD hT1 hOm hlo hhi
  apply first h1 h2 h3 X (Reg.pos s) k.Y Ct D hY hCt hD
  unfold Box.FirstTest
  intro ell h1' h2'
  exact hT1 D hOm hlo hhi ell h1' h2'

end BoxRootL2
end


-- 原模块 BoxB1AlgebraProof
section
namespace BoxPieces

theorem det_act (B : Box.Mat) (k l : Count.Vec) :
    Count.det (Box.act B k) (Box.act B l) = B.det * Count.det k l := by
  simp only [Count.det, Box.act, Matrix.det_fin_two]
  ring

theorem detIdentity : DetIdentity := by
  intro B D eps hD hB k l
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hD)
  constructor
  · rw [det_act, hB]
  · rw [det_act, hB]
    rw [show eps * (D : ℤ) * Count.det k l =
      (eps * Count.det k l) * (D : ℤ) by ring]
    exact Int.mul_ediv_cancel _ hD0

end BoxPieces
end


-- 原模块 BoxB1TransportProof
section
namespace BoxPieces

theorem base_det (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) :
    (baseMatrix X zStar D).det = -(D : ℤ) := by
  have hw : Count.det zStar.val (Count.w_z X.W zStar) = 1 := X.W.det_one zStar
  calc
    (baseMatrix X zStar D).det = -(D : ℤ) * Count.det zStar.val (Count.w_z X.W zStar) := by
      simp only [baseMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Count.det]
      ring
    _ = -(D : ℤ) := by rw [hw, mul_one]

theorem tau_ne_zero (X : Dirty.Data) (zStar : X.Zz.Pos) :
    Count.tau X.ρ zStar.val ≠ 0 := by
  intro h
  have hb := (X.Zz.ratio_bounds zStar.val zStar.property zStar.val zStar.property).1
  rw [h, zero_div] at hb
  norm_num at hb

theorem coordinates (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (z : Count.Vec)
    (hdiv : (D : ℤ) ∣ Count.det zStar.val z) :
    z = Box.act (baseMatrix X zStar D)
      (Count.det zStar.val z / (D : ℤ), Count.det z (Count.w_z X.W zStar)) := by
  have hw : Count.det zStar.val (Count.w_z X.W zStar) = 1 := X.W.det_one zStar
  have hj := Int.ediv_mul_cancel hdiv
  apply Prod.ext
  · change z.1 = (D : ℤ) * (Count.w_z X.W zStar).1 *
        (Count.det zStar.val z / (D : ℤ)) + zStar.val.1 * Count.det z (Count.w_z X.W zStar)
    calc
      z.1 = Count.det zStar.val (Count.w_z X.W zStar) * z.1 := by rw [hw, one_mul]
      _ = Count.det zStar.val z * (Count.w_z X.W zStar).1 +
          zStar.val.1 * Count.det z (Count.w_z X.W zStar) := by unfold Count.det; ring
      _ = _ := by
        conv_lhs => rw [← hj]
        ring
  · change z.2 = (D : ℤ) * (Count.w_z X.W zStar).2 *
        (Count.det zStar.val z / (D : ℤ)) + zStar.val.2 * Count.det z (Count.w_z X.W zStar)
    calc
      z.2 = Count.det zStar.val (Count.w_z X.W zStar) * z.2 := by rw [hw, one_mul]
      _ = Count.det zStar.val z * (Count.w_z X.W zStar).2 +
          zStar.val.2 * Count.det z (Count.w_z X.W zStar) := by unfold Count.det; ring
      _ = _ := by
        conv_lhs => rw [← hj]
        ring

theorem tau_act (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (u : Count.Vec) :
    Count.tau X.ρ (Box.act (baseMatrix X zStar D) u) =
      (u.2 : ℝ) * Count.tau X.ρ zStar.val +
      (u.1 : ℝ) * (D : ℝ) * Count.tau X.ρ (Count.w_z X.W zStar) := by
  simp only [Count.tau, Box.act, baseMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

theorem stripTransport : StripTransport := by
  refine ⟨base_det, ?_⟩
  intro X zStar D Y Ct hY z hz
  let u : Count.Vec := (Count.det zStar.val z / (D : ℤ), Count.det z (Count.w_z X.W zStar))
  have hcoord : z = Box.act (baseMatrix X zStar D) u := coordinates X zStar D z hz.2.1
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hratio : (Box.latticePoint Y (Box.alpha X zStar D) u).2 =
      Count.tau X.ρ z / Count.tau X.ρ zStar.val := by
    change (u.2 : ℝ) + (u.1 : ℝ) * ((D : ℝ) *
      (Count.tau X.ρ (Count.w_z X.W zStar) / Count.tau X.ρ zStar.val)) = _
    conv_rhs => rw [hcoord, tau_act]
    field_simp [tau_ne_zero X zStar]
  refine ⟨u, hcoord, ?_, ?_, ?_⟩
  · change |((Count.det zStar.val z / (D : ℤ) : ℤ) : ℝ) / Y| ≤ Ct
    rw [abs_div, abs_of_pos hYp]
    exact (div_le_iff₀ hYp).2 hz.2.2
  · rw [hratio]
    exact (X.Zz.ratio_bounds zStar.val zStar.property z hz.1).1
  · rw [hratio]
    exact (X.Zz.ratio_bounds zStar.val zStar.property z hz.1).2

end BoxPieces
end


-- 原模块 L2Lemmas
section
/-! Proof lemmas for L2.Main (generic 2D lattice box). Definitions are imported from the frozen L2Defs. -/

namespace L2

/-- Real inner product of the two embedded lattice vectors. -/
noncomputable def ip (Y a : ℝ) (u v : ℤ × ℤ) : ℝ :=
  ((u.1 : ℝ) / Y) * ((v.1 : ℝ) / Y) + ((u.2 : ℝ) + (u.1 : ℝ) * a) * ((v.2 : ℝ) + (v.1 : ℝ) * a)

lemma Q_nonneg (Y a : ℝ) (v : ℤ × ℤ) : 0 ≤ Q Y a v := by
  unfold Q; positivity

lemma ip_self (Y a : ℝ) (v : ℤ × ℤ) : ip Y a v v = Q Y a v := by
  unfold ip Q; ring

/-- Lagrange identity: (det_R)^2 + ip^2 = |u|^2 |v|^2, with det_R = det_Z / Y. -/
lemma lagrange {Y : ℝ} (hY : Y ≠ 0) (a : ℝ) (u v : ℤ × ℤ) :
    ((det u v : ℝ) / Y) ^ 2 + (ip Y a u v) ^ 2 = Q Y a u * Q Y a v := by
  unfold det ip Q; push_cast; field_simp; ring

lemma det_sq_le {Y : ℝ} (hY : 0 < Y) (a : ℝ) (u v : ℤ × ℤ) :
    ((det u v : ℝ)) ^ 2 ≤ Y ^ 2 * (Q Y a u * Q Y a v) := by
  have h := lagrange hY.ne' a u v
  have h2 : ((det u v : ℝ) / Y) ^ 2 ≤ Q Y a u * Q Y a v := by nlinarith [sq_nonneg (ip Y a u v)]
  have h3 : ((det u v : ℝ) / Y) ^ 2 = ((det u v : ℝ)) ^ 2 / Y ^ 2 := by rw [div_pow]
  rw [h3, div_le_iff₀ (by positivity)] at h2
  linarith

lemma Q_pos {Y : ℝ} (hY : 0 < Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < Q Y a v := by
  rcases lt_or_eq_of_le (Q_nonneg Y a v) with h | h
  · exact h
  · exfalso; apply hv
    have h1 : ((v.1 : ℝ) / Y) ^ 2 = 0 := by
      unfold Q at h; nlinarith [sq_nonneg ((v.1 : ℝ) / Y), sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    have h2 : ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2 = 0 := by
      unfold Q at h; nlinarith [sq_nonneg ((v.1 : ℝ) / Y), sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    have hl : (v.1 : ℝ) = 0 := by
      have h1' : (v.1 : ℝ) / Y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      rcases div_eq_zero_iff.mp h1' with h | h
      · exact h
      · exact absurd h hY.ne'
    have hh : (v.2 : ℝ) = 0 := by
      have h2' : (v.2 : ℝ) + (v.1 : ℝ) * a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      rw [hl] at h2'; simpa using h2'
    exact Prod.ext (by exact_mod_cast hl) (by exact_mod_cast hh)

/-- Every nonzero lattice vector has Y*len >= 1 when Y >= 1 (no test needed). -/
lemma one_le_Y_mul_len {Y : ℝ} (hY : 1 ≤ Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    1 ≤ Y * len Y a v := by
  have hY0 : 0 < Y := by linarith
  unfold len
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by
      intro h2; exact hv (Prod.ext h1 h2)
    have h2r : (1 : ℝ) ≤ |(v.2 : ℝ)| := by
      have : (1 : ℤ) ≤ |v.2| := Int.one_le_abs h2
      exact_mod_cast this
    have hle : |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ Real.sqrt (Q Y a v) := by
      apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((v.1 : ℝ) / Y)]
    have h1r : (v.1 : ℝ) = 0 := by exact_mod_cast h1
    rw [h1r, zero_mul, add_zero] at hle
    nlinarith
  · have h1r : (1 : ℝ) ≤ |(v.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |v.1| := Int.one_le_abs h1
      exact_mod_cast this
    have hle : |(v.1 : ℝ) / Y| ≤ Real.sqrt (Q Y a v) := by
      apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hle
    linarith

/-- (G1, lower bound) The first test gives len >= Y^-0.8 for every nonzero vector. -/
theorem lower {Y a : ℝ} (hY : 1 ≤ Y) (ht : Test Y a) {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    Y ^ (-0.8 : ℝ) ≤ len Y a u := by
  have hY0 : 0 < Y := by linarith
  have h08 : Y ^ (-0.8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hA : |(u.1 : ℝ) / Y| ≤ len Y a u := by
    unfold len; apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((u.2 : ℝ) + (u.1 : ℝ) * a)]
  have hB : |(u.2 : ℝ) + (u.1 : ℝ) * a| ≤ len Y a u := by
    unfold len; apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((u.1 : ℝ) / Y)]
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := by
      intro h2; exact hu (Prod.ext h1 h2)
    have h2r : (1 : ℝ) ≤ |(u.2 : ℝ)| := by
      have : (1 : ℤ) ≤ |u.2| := Int.one_le_abs h2
      exact_mod_cast this
    have h1r : (u.1 : ℝ) = 0 := by exact_mod_cast h1
    rw [h1r, zero_mul, add_zero] at hB
    linarith
  · by_cases hsmall : |(u.1 : ℝ)| ≤ Y ^ (0.2 : ℝ)
    · -- tested range
      set ell : ℕ := u.1.natAbs with hell
      have hellr : (ell : ℝ) = |(u.1 : ℝ)| := by
        rw [hell, Nat.cast_natAbs, Int.cast_abs]
      have hell1 : 1 ≤ ell := by
        rw [hell]; exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h1)
      have htest := ht ell hell1 (by rw [hellr]; exact hsmall)
      have hround : |(ell : ℝ) * a - round ((ell : ℝ) * a)| ≤ |(u.2 : ℝ) + (u.1 : ℝ) * a| := by
        rcases le_or_gt 0 (u.1 : ℝ) with hpos | hneg
        · rw [hellr, abs_of_nonneg hpos]
          have := round_le ((u.1 : ℝ) * a) (-u.2)
          calc |(u.1 : ℝ) * a - round ((u.1 : ℝ) * a)| ≤ |(u.1 : ℝ) * a - ((-u.2 : ℤ) : ℝ)| := this
            _ = |(u.2 : ℝ) + (u.1 : ℝ) * a| := by push_cast; ring_nf
        · rw [hellr, abs_of_neg hneg]
          have := round_le (-(u.1 : ℝ) * a) (u.2)
          calc |-(u.1 : ℝ) * a - round (-(u.1 : ℝ) * a)| ≤ |-(u.1 : ℝ) * a - ((u.2 : ℤ) : ℝ)| := this
            _ = |(u.2 : ℝ) + (u.1 : ℝ) * a| := by
              rw [show -(u.1 : ℝ) * a - ((u.2 : ℤ) : ℝ) = -((u.2 : ℝ) + (u.1 : ℝ) * a) by ring,
                abs_neg]
      have h78 : Y ^ (-0.8 : ℝ) ≤ Y ^ (-0.7 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      linarith
    · -- large |l|: first coordinate
      push Not at hsmall
      have hpow : Y ^ (-0.8 : ℝ) = Y ^ (0.2 : ℝ) / Y := by
        rw [← Real.rpow_sub_one hY0.ne']; norm_num
      rw [abs_div, abs_of_pos hY0] at hA
      have : Y ^ (0.2 : ℝ) / Y < |(u.1 : ℝ)| / Y := div_lt_div_of_pos_right hsmall hY0
      linarith

/-- (G1, upper bound) Dirichlet (Real.exists_int_int_abs_mul_sub_le) with n = floor(sqrt Y):
some nonzero vector has Q <= 2/Y. -/
theorem dirichlet {Y : ℝ} (hY : 1 ≤ Y) (a : ℝ) : ∃ u : ℤ × ℤ, u ≠ (0, 0) ∧ Q Y a u ≤ 2 / Y := by
  have hY0 : 0 < Y := by linarith
  set n : ℕ := ⌊Real.sqrt Y⌋₊ with hn
  have hs1 : 1 ≤ Real.sqrt Y := by rw [Real.one_le_sqrt]; exact hY
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast hs1)
  have hnle : (n : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
  have hnlt : Real.sqrt Y < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le a (n := n) (by omega)
  refine ⟨(k, -j), ?_, ?_⟩
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hkY : (k : ℝ) ^ 2 ≤ Y := by
      have : (k : ℝ) ≤ Real.sqrt Y := le_trans hkn' hnle
      nlinarith
    have hn1r : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hYn : Y < ((n : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg Y]
    have hfrac : ((-j : ℤ) : ℝ) + (k : ℝ) * a = (k : ℝ) * a - j := by push_cast; ring
    have h2 : (((-j : ℤ) : ℝ) + (k : ℝ) * a) ^ 2 ≤ 1 / Y := by
      rw [hfrac]
      have habs : |(k : ℝ) * a - j| ≤ 1 / ((n : ℝ) + 1) := hjk
      have hsq' : ((k : ℝ) * a - j) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / Y := by
        rw [div_pow, one_pow]; exact one_div_le_one_div_of_le hY0 hYn.le
      linarith
    have h1 : ((k : ℝ) / Y) ^ 2 ≤ 1 / Y := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hY0]; nlinarith
    show ((k : ℝ) / Y) ^ 2 + (((-j : ℤ) : ℝ) + (k : ℝ) * a) ^ 2 ≤ 2 / Y
    have : (2 : ℝ) / Y = 1 / Y + 1 / Y := by ring
    linarith

/-- An attained minimum of Q over nonzero integer pairs. -/
theorem exists_min {Y : ℝ} (hY : 0 < Y) (a : ℝ) :
    ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a v ≤ Q Y a u := by
  set N : ℤ := ⌈Y⌉ with hN
  set M : ℤ := ⌈1 + Y * |a|⌉ with hM
  have hN0 : (0 : ℤ) ≤ N := by
    rw [hN]; exact Int.ceil_nonneg hY.le
  have hM1 : (1 : ℤ) ≤ M := by
    rw [hM]; apply Int.le_ceil_iff.mpr; push_cast; nlinarith [abs_nonneg a]
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-M) M)).filter (fun v => v ≠ (0, 0) ∧ Q Y a v ≤ 1)
  have hbox : ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a u ≤ 1 → u ∈ S := by
    intro u hu hQ
    have hA : |(u.1 : ℝ) / Y| ≤ 1 := by
      have : ((u.1 : ℝ) / Y) ^ 2 ≤ 1 := by
        unfold Q at hQ; nlinarith [sq_nonneg ((u.2 : ℝ) + (u.1 : ℝ) * a)]
      exact (sq_le_one_iff_abs_le_one _).mp this
    have hB : |(u.2 : ℝ) + (u.1 : ℝ) * a| ≤ 1 := by
      have : ((u.2 : ℝ) + (u.1 : ℝ) * a) ^ 2 ≤ 1 := by
        unfold Q at hQ; nlinarith [sq_nonneg ((u.1 : ℝ) / Y)]
      exact (sq_le_one_iff_abs_le_one _).mp this
    rw [abs_div, abs_of_pos hY, div_le_one hY] at hA
    have hNr : Y ≤ (N : ℝ) := Int.le_ceil Y
    have hMr : 1 + Y * |a| ≤ (M : ℝ) := Int.le_ceil _
    have h2 : |(u.2 : ℝ)| ≤ 1 + Y * |a| := by
      have e : (u.2 : ℝ) = ((u.2 : ℝ) + (u.1 : ℝ) * a) - (u.1 : ℝ) * a := by ring
      have t1 : |(u.2 : ℝ)| ≤ |(u.2 : ℝ) + (u.1 : ℝ) * a| + |(u.1 : ℝ) * a| := by
        conv_lhs => rw [e]
        exact abs_sub _ _
      have t2 : |(u.1 : ℝ) * a| ≤ Y * |a| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg a)
      linarith
    have hu1 : |u.1| ≤ N := by
      have : (|u.1| : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hu2 : |u.2| ≤ M := by
      have : (|u.2| : ℝ) ≤ (M : ℝ) := by push_cast; linarith
      exact_mod_cast this
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp hu1, abs_le.mp hu2⟩, hu, hQ⟩
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ S := by
    apply hbox
    · intro h; have := congrArg Prod.snd h; simp at this
    · unfold Q; simp
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (Q Y a) ⟨_, h01⟩
  have hvS' := (Finset.mem_filter.mp hvS).2
  refine ⟨v, hvS'.1, fun u hu => ?_⟩
  by_cases hQ : Q Y a u ≤ 1
  · exact hvmin u (hbox u hu hQ)
  · push Not at hQ; linarith [hvS'.2]

/-- A Q-minimal nonzero vector is primitive. -/
theorem min_primitive {Y : ℝ} (hY : 0 < Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0))
    (hmin : ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a v ≤ Q Y a u) : Int.gcd v.1 v.2 = 1 := by
  set g : ℕ := Int.gcd v.1 v.2 with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [hg, Int.gcd_eq_zero_iff] at h; exact hv (Prod.ext h.1 h.2)
  obtain ⟨l', hl'⟩ : (g : ℤ) ∣ v.1 := Int.gcd_dvd_left ..
  obtain ⟨h', hh'⟩ : (g : ℤ) ∣ v.2 := Int.gcd_dvd_right ..
  have hu : ((l', h') : ℤ × ℤ) ≠ (0, 0) := by
    intro h
    have e1 : l' = 0 := congrArg Prod.fst h
    have e2 : h' = 0 := congrArg Prod.snd h
    apply hv; refine Prod.ext ?_ ?_
    · simp [hl', e1]
    · simp [hh', e2]
  have hQ : Q Y a v = (g : ℝ) ^ 2 * Q Y a (l', h') := by
    unfold Q; rw [hl', hh']; push_cast; ring
  have hle := hmin _ hu
  have hpos := Q_pos hY a hu
  have hg1 : (g : ℝ) ^ 2 ≤ 1 := by
    rw [hQ] at hle; nlinarith
  have hgr : (g : ℝ) ≤ 1 := by nlinarith [show (0 : ℝ) ≤ g from Nat.cast_nonneg g]
  have : g ≤ 1 := by exact_mod_cast hgr
  omega

end L2
end


-- 原模块 L2BoxProof
section
/-!
(G2) reduced basis and Cramer box, (G3) composition with explicit constants.
Route: b1 = a Q-minimal nonzero vector (exists_min), primitive (min_primitive),
Bezout completion w with det b1 w = 1, size reduction b2 = w - round(ip/Q) * b1.
No "second minimum" and no generation argument is needed: det b1 b2 = 1 over ℤ.
-/

namespace L2

/-- (G2) A reduced, unimodular basis: b1 shortest, |ip b1 b2| <= Q b1 / 2,
Q b1 <= Q b2, and 3 Q(b1) Q(b2) <= 4 / Y^2 (i.e. |b1||b2| <= (2/sqrt 3) covol). -/
theorem reduced_basis {Y : ℝ} (hY : 0 < Y) (a : ℝ) :
    ∃ b1 b2 : ℤ × ℤ, b1 ≠ (0, 0) ∧ det b1 b2 = 1 ∧
      (∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a b1 ≤ Q Y a u) ∧
      Q Y a b1 ≤ Q Y a b2 ∧
      |ip Y a b1 b2| ≤ Q Y a b1 / 2 ∧
      3 * (Q Y a b1 * Q Y a b2) ≤ 4 / Y ^ 2 := by
  obtain ⟨b1, hb1, hmin⟩ := exists_min hY a
  have hprim := min_primitive hY a hb1 hmin
  have hbez := Int.gcd_eq_gcd_ab b1.1 b1.2
  rw [hprim] at hbez
  set w : ℤ × ℤ := (-(Int.gcdB b1.1 b1.2), Int.gcdA b1.1 b1.2) with hw
  have hdetw : det b1 w = 1 := by
    show b1.1 * Int.gcdA b1.1 b1.2 - b1.2 * (-(Int.gcdB b1.1 b1.2)) = 1
    push_cast at hbez
    linear_combination -1 * hbez
  have hQ1 := Q_pos hY a hb1
  set m : ℤ := round (ip Y a b1 w / Q Y a b1) with hm
  set b2 : ℤ × ℤ := (w.1 - m * b1.1, w.2 - m * b1.2) with hb2
  have hdet : det b1 b2 = 1 := by
    have : det b1 b2 = det b1 w := by simp only [det, hb2]; ring
    rw [this, hdetw]
  have hb2ne : b2 ≠ (0, 0) := by
    intro h; rw [h] at hdet; simp [det] at hdet
  have hip : ip Y a b1 b2 = ip Y a b1 w - (m : ℝ) * Q Y a b1 := by
    simp only [ip, Q, hb2]; push_cast; ring
  have hred : |ip Y a b1 b2| ≤ Q Y a b1 / 2 := by
    rw [hip]
    have hr := abs_sub_round (ip Y a b1 w / Q Y a b1)
    rw [← hm] at hr
    have e : ip Y a b1 w - (m : ℝ) * Q Y a b1 = (ip Y a b1 w / Q Y a b1 - m) * Q Y a b1 := by
      rw [sub_mul, div_mul_cancel₀ _ hQ1.ne']
    rw [e, abs_mul, abs_of_pos hQ1]
    nlinarith
  have hle12 := hmin b2 hb2ne
  have hlag := lagrange hY.ne' a b1 b2
  rw [hdet] at hlag
  have hQ2 : 0 < Q Y a b2 := Q_pos hY a hb2ne
  have hipsq : (ip Y a b1 b2) ^ 2 ≤ (Q Y a b1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have hprod : 3 * (Q Y a b1 * Q Y a b2) ≤ 4 / Y ^ 2 := by
    have e : ((((1 : ℤ) : ℝ)) / Y) ^ 2 = 1 / Y ^ 2 := by rw [Int.cast_one, div_pow, one_pow]
    rw [e] at hlag
    have : (Q Y a b1 / 2) ^ 2 ≤ Q Y a b1 * Q Y a b2 / 4 := by nlinarith
    have h4 : (4 : ℝ) / Y ^ 2 = 4 * (1 / Y ^ 2) := by ring
    rw [h4]; nlinarith
  exact ⟨b1, b2, hb1, hdet, hmin, hle12, hred, hprod⟩

/-- Cramer: with det b1 b2 = 1, v = det(v,b2) b1 + det(b1,v) b2. -/
lemma cramer (b1 b2 v : ℤ × ℤ) (hdet : det b1 b2 = 1) :
    v = (det v b2 * b1.1 + det b1 v * b2.1, det v b2 * b1.2 + det b1 v * b2.2) := by
  unfold det at *
  refine Prod.ext ?_ ?_
  · simp only; linear_combination (-v.1) * hdet
  · simp only; linear_combination (-v.2) * hdet

/-- (G2) Coefficient bound: Q v <= R^2 gives |k1| <= Y R |b2| and |k2| <= Y R |b1|. -/
lemma coeff_bound {Y : ℝ} (hY : 0 < Y) (a : ℝ) (b1 b2 v : ℤ × ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hv : Q Y a v ≤ R ^ 2) :
    |((det v b2 : ℤ) : ℝ)| ≤ Y * R * len Y a b2 ∧ |((det b1 v : ℤ) : ℝ)| ≤ Y * R * len Y a b1 := by
  have hs1 : len Y a b1 ^ 2 = Q Y a b1 := Real.sq_sqrt (Q_nonneg Y a b1)
  have hs2 : len Y a b2 ^ 2 = Q Y a b2 := Real.sq_sqrt (Q_nonneg Y a b2)
  have hl1 : 0 ≤ len Y a b1 := Real.sqrt_nonneg _
  have hl2 : 0 ≤ len Y a b2 := Real.sqrt_nonneg _
  constructor
  · apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hY.le hR) hl2)
    have h := det_sq_le hY a v b2
    have hq2 := Q_nonneg Y a b2
    calc ((det v b2 : ℤ) : ℝ) ^ 2 ≤ Y ^ 2 * (Q Y a v * Q Y a b2) := h
      _ ≤ Y ^ 2 * (R ^ 2 * Q Y a b2) := by gcongr
      _ = (Y * R * len Y a b2) ^ 2 := by rw [mul_pow, mul_pow, hs2]; ring
  · apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hY.le hR) hl1)
    have h := det_sq_le hY a b1 v
    have hq1 := Q_nonneg Y a b1
    calc ((det b1 v : ℤ) : ℝ) ^ 2 ≤ Y ^ 2 * (Q Y a b1 * Q Y a v) := h
      _ ≤ Y ^ 2 * (Q Y a b1 * R ^ 2) := by gcongr
      _ = (Y * R * len Y a b1) ^ 2 := by rw [mul_pow, mul_pow, hs1]; ring

/-- The strip {|l| <= Ct Y, |h + l a| <= 16} lies in the Euclidean ball of radius Ct + 16. -/
lemma strip_Q_le {Y a Ct : ℝ} (hY : 0 < Y) (hCt : 0 ≤ Ct) (v : ℤ × ℤ)
    (h1 : |(v.1 : ℝ)| ≤ Ct * Y) (h2 : |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16) :
    Q Y a v ≤ (Ct + 16) ^ 2 := by
  have hA : |(v.1 : ℝ) / Y| ≤ Ct := by
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]; exact h1
  have hA2 : ((v.1 : ℝ) / Y) ^ 2 ≤ Ct ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hB2 : ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2 ≤ 16 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold Q; nlinarith

/-- (G1 + G2 + G3) Everything B1's first conjunct needs from lattice geometry,
in the frozen forms (LatticeFacts / BoxExists shapes), with C = 4 (Ct+16)^2.
Sharper constants proved on the way: A*A' <= 2 R^2 Y, A <= 2 R Y^0.8,
A'^2 <= 2 R^2 Y, A' >= R, with R = Ct + 16. -/
theorem box {Y a Ct : ℝ} (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (ht : Test Y a) :
    (∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ (∀ u : ℤ × ℤ, u ≠ (0, 0) → len Y a v ≤ len Y a u) ∧
        Y ^ (-0.8 : ℝ) ≤ len Y a v ∧ len Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))) ∧
    ∃ (b1 b2 : ℤ × ℤ) (A A' : ℝ), det b1 b2 = 1 ∧ 1 ≤ A ∧ 1 ≤ A' ∧
      A * A' ≤ 4 * (Ct + 16) ^ 2 * Y ∧
      A ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧ A' ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧
      ∀ v : ℤ × ℤ, |(v.1 : ℝ)| ≤ Ct * Y → |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16 →
        ∃ k1 k2 : ℤ, v = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) ∧
          |(k1 : ℝ)| ≤ A ∧ |(k2 : ℝ)| ≤ A' := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨b1, b2, hb1, hdet, hmin, hle12, _hred, hprod⟩ := reduced_basis hY0 a
  obtain ⟨u0, hu0, hQu0⟩ := dirichlet hY a
  have hQ1up : Q Y a b1 ≤ 2 / Y := le_trans (hmin u0 hu0) hQu0
  have hlow : Y ^ (-0.8 : ℝ) ≤ len Y a b1 := lower hY ht hb1
  have hYs1 : 1 ≤ Y * len Y a b1 := one_le_Y_mul_len hY a hb1
  set s1 := len Y a b1 with hs1def
  set s2 := len Y a b2 with hs2def
  have hs1sq : s1 ^ 2 = Q Y a b1 := Real.sq_sqrt (Q_nonneg Y a b1)
  have hs2sq : s2 ^ 2 = Q Y a b2 := Real.sq_sqrt (Q_nonneg Y a b2)
  have hs1nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs12 : s1 ≤ s2 := Real.sqrt_le_sqrt hle12
  have hp8 : 0 < Y ^ (-0.8 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hs1pos : 0 < s1 := lt_of_lt_of_le hp8 hlow
  -- product of lengths: (s1 s2)^2 = Q1 Q2 <= 4/(3Y^2) <= 4/Y^2, so s1 s2 <= 2/Y
  have hss : s1 * s2 ≤ 2 / Y := by
    have h1 : (s1 * s2) ^ 2 ≤ (2 / Y) ^ 2 := by
      rw [mul_pow, hs1sq, hs2sq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h4 : (0 : ℝ) ≤ 4 / Y ^ 2 := by positivity
      linarith
    exact le_of_sq_le_sq h1 (by positivity)
  -- the rpow facts
  have hY8 : 1 ≤ Y ^ (0.8 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hinv : Y ^ (-0.8 : ℝ) * Y ^ (0.8 : ℝ) = 1 := by
    rw [← Real.rpow_add hY0]; norm_num
  have hY8Y : Y ≤ (Y ^ (0.8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ ((0.8 : ℝ) * ((2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hh : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    rw [show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have e2 : (2 : ℝ) / Y = 2 * (1 / Y) := by ring
  have hYinv : (0 : ℝ) ≤ 1 / Y := by positivity
  set R := Ct + 16 with hR
  have hR16 : 16 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hYR : Y ^ 2 * R ^ 2 * (2 / Y) = 2 * R ^ 2 * Y := by
    rw [mul_div_assoc', div_eq_iff hY0.ne']; ring
  refine ⟨⟨b1, hb1, fun u hu => Real.sqrt_le_sqrt (hmin u hu), hlow, ?_⟩, ?_⟩
  · -- len b1 <= sqrt(2/Y) <= 2 Y^(-1/2)
    show s1 ≤ 2 * Y ^ (-(1 / 2 : ℝ))
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs1sq, mul_pow, hh, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith
  · refine ⟨b1, b2, Y * R * s2, Y * R * s1, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1 <= A
      have hYs : Y * s1 ≤ Y * s2 := mul_le_mul_of_nonneg_left hs12 hY0.le
      have hYs2 : 1 ≤ Y * s2 := le_trans hYs1 hYs
      nlinarith [mul_le_mul_of_nonneg_left hYs2 hR0]
    · nlinarith [mul_le_mul_of_nonneg_left hYs1 hR0]
    · -- A A' = Y^2 R^2 s1 s2 <= 2 R^2 Y
      have e : Y * R * s2 * (Y * R * s1) = Y ^ 2 * R ^ 2 * (s1 * s2) := by ring
      rw [e]
      have hRY : 0 ≤ R ^ 2 * Y := by positivity
      calc Y ^ 2 * R ^ 2 * (s1 * s2) ≤ Y ^ 2 * R ^ 2 * (2 / Y) := by gcongr
        _ = 2 * R ^ 2 * Y := hYR
        _ ≤ 4 * R ^ 2 * Y := by linarith
    · -- A = Y R s2 <= 2 R / s1 <= 2 R Y^0.8
      have h1 : Y * s2 ≤ 2 / s1 := by
        rw [le_div_iff₀ hs1pos]
        have := hss
        rw [le_div_iff₀ hY0] at this
        calc Y * s2 * s1 = s1 * s2 * Y := by ring
          _ ≤ 2 := this
      have h2 : 2 / s1 ≤ 2 * Y ^ (0.8 : ℝ) := by
        rw [div_le_iff₀ hs1pos]
        have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 2 * Y ^ (0.8 : ℝ) by positivity)
        linarith
      have h3 : 0 ≤ (4 * R ^ 2 - 2 * R) * Y ^ (0.8 : ℝ) :=
        mul_nonneg (by nlinarith) (by positivity)
      calc Y * R * s2 = R * (Y * s2) := by ring
        _ ≤ R * (2 * Y ^ (0.8 : ℝ)) := mul_le_mul_of_nonneg_left (le_trans h1 h2) hR0
        _ ≤ 4 * R ^ 2 * Y ^ (0.8 : ℝ) := by linarith
    · -- A' = Y R s1, A'^2 = Y^2 R^2 Q1 <= 2 R^2 Y <= (4 R^2 Y^0.8)^2
      apply le_of_sq_le_sq _ (by positivity)
      have hR2 : 2 * R ^ 2 ≤ 16 * R ^ 4 := by
        nlinarith [mul_nonneg (sq_nonneg R) (show (0 : ℝ) ≤ 8 * R ^ 2 - 1 by nlinarith)]
      calc (Y * R * s1) ^ 2 = Y ^ 2 * R ^ 2 * Q Y a b1 := by rw [mul_pow, mul_pow, hs1sq]
        _ ≤ Y ^ 2 * R ^ 2 * (2 / Y) := by gcongr
        _ = 2 * R ^ 2 * Y := hYR
        _ ≤ 16 * R ^ 4 * Y := mul_le_mul_of_nonneg_right hR2 hY0.le
        _ ≤ 16 * R ^ 4 * (Y ^ (0.8 : ℝ)) ^ 2 := by gcongr
        _ = (4 * R ^ 2 * Y ^ (0.8 : ℝ)) ^ 2 := by ring
    · intro v h1 h2
      have hQv := strip_Q_le hY0 hCt v h1 h2
      obtain ⟨c1, c2⟩ := coeff_bound hY0 a b1 b2 v hR0 hQv
      exact ⟨det v b2, det b1 v, cramer b1 b2 v hdet, c1, c2⟩

theorem box2D : Box2D := fun _ _ _ hY hCt ht => box hY hCt ht

theorem pins : Pins := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : Q 1 0 (3, 4) = (5 : ℝ) ^ 2 := by unfold Q; norm_num
    unfold len; rw [h]; exact Real.sqrt_sq (by norm_num)
  · have h : Q 1024 ((1 : ℝ) / 5) (5, -1) = ((5 : ℝ) / 1024) ^ 2 := by unfold Q; norm_num
    unfold len; rw [h]; exact Real.sqrt_sq (by norm_num)
  · decide
  · decide
  · intro h
    have h1 := h 1 le_rfl (by rw [Nat.cast_one]; exact Real.one_le_rpow (by norm_num) (by norm_num))
    have h0 : |((1 : ℕ) : ℝ) * 0 - round (((1 : ℕ) : ℝ) * 0)| = 0 := by simp
    rw [h0] at h1
    linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 1024 by norm_num) (-0.7 : ℝ)]

theorem main : Main := ⟨pins, box2D⟩

end L2
end


-- 原模块 BoxB3
section
/-!
# B3 of Box: the exponential-sum bound and the bound on `‖V‖²` (the paper 765-769)

Frozen definitions and closed statements; no proofs. Imports the byte-identical RegDefs.lean
(sha256 cb2fcd4e..., Core / Dirty; node n4 here) for `Reg.IsBound` and `Reg.normSq`,
and otherwise Mathlib only.

* `dZ x = |x - round x|`, the paper's `‖x‖` (distance to the nearest integer). Same body as
 `Dirty.dZ` in Dirty's frozen DirtyDefs.lean (sha256 760cc6d8...), restated here under the
 name `BoxB3.dZ` so that this file does not import the DirtyDefs chain.
* `symBox A = {h ∈ ℤ | |h| ≤ A}` as a `Finset ℤ` (pinned: `h ∈ symBox A ↔ |h| ≤ A` for every real `A`).
* `mterm B x` is `min(B, ‖x‖⁻¹)` when `‖x‖ ≠ 0` and `B` when `‖x‖ = 0`: the paper's summand
 `min(B', ‖hξ‖⁻¹)` of line 767 at `x = hξ`. Lean's `0⁻¹ = 0` is not used: the term is `B` at `h = 0`
 and at every `h` with `hξ ∈ ℤ` (pinned).
* `e x = exp(2πix)`; `Vmat ξ A B = (e(ξhk))` with rows `h ∈ symBox A` and columns `k ∈ symBox B`,
 the paper's `V = (e(ξhk))_{|h| ≤ A', |k| ≤ B'}` (line 765).
* `Reg.IsBound M c` (RegDefs) says `0 ≤ c` and `Reg.normSq (M x) ≤ c² Reg.normSq x` for every `x`:
 `c` bounds the ℓ²→ℓ² operator norm. For `M ≥ 0`, `Reg.IsBound V (√M)` is `‖V‖² ≤ M`.

Statements (paper line 767, with the hypotheses of line 765; `A, B` are the paper's `A', B'`):
* `SumBound` : `∑_{|h| ≤ 2A} min(B, ‖hξ‖⁻¹) ≤ 16 (A/d + 1)(B + d log 2d)` (second `≪` of line 767);
* `GramBound` : `‖V‖² ≤ ∑_{|h| ≤ 2A} (2 min(B, ‖hξ‖⁻¹) + 1)` for every real `ξ` (first `≪`);
* `NormBound` : `‖V‖² ≤ 40 (A/d + 1)(B + d log 2d)`, the form line 769 uses;
* `Main = DefsPins ∧ SumBound ∧ GramBound ∧ NormBound` (the B3 root);
* `NonVac = NonVacAt 1 100 100 (1/100) 10⁴ 10⁶`: every hypothesis holds, the sum is positive, `16(…)` is
 below the term count `#{|h| ≤ 2A}·B`, and `40(…)` is below the trivial (Frobenius) bound
 `#{|h| ≤ A}·#{|k| ≤ B}` for `‖V‖²`.
-/

namespace BoxB3

/-- `‖x‖`, the distance from `x` to the nearest integer (same body as `Dirty.dZ`). -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

/-- The integers `h` with `|h| ≤ A`, as a finset; empty when `A < 0`. -/
noncomputable def symBox (A : ℝ) : Finset ℤ := Finset.Icc (-⌊A⌋) ⌊A⌋

/-- The summand of line 767: `min(B, ‖x‖⁻¹)` if `‖x‖ ≠ 0`, and `B` if `‖x‖ = 0`. -/
noncomputable def mterm (B x : ℝ) : ℝ := if dZ x = 0 then B else min B (dZ x)⁻¹

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- The paper's `V = (e(ξhk))_{|h| ≤ A, |k| ≤ B}` (line 765). -/
noncomputable def Vmat (ξ A B : ℝ) : Matrix (symBox A) (symBox B) ℂ :=
  fun h k => e (ξ * ((h : ℤ) : ℝ) * ((k : ℤ) : ℝ))

/-- Pins: `‖·‖` on four values; the box of integers (membership for every real `A`, three sizes);
the summand is `B` at `h = 0` and wherever `‖hξ‖ = 0`, and `min(B, ‖x‖⁻¹)` on three values; `e` on
three values and one entry of `V`; `Reg.IsBound` gives the identity of `ℂ²` the bound `1` and not
`99/100`. -/
def DefsPins : Prop :=
  dZ (3 / 10) = 3 / 10 ∧ dZ (7 / 10) = 3 / 10 ∧ dZ (-5 / 4) = 1 / 4 ∧ dZ 2 = 0 ∧
  (∀ (A : ℝ) (h : ℤ), h ∈ symBox A ↔ |(h : ℝ)| ≤ A) ∧
  (symBox (5 / 2)).card = 5 ∧ (symBox 0).card = 1 ∧ (symBox (-1 / 2)).card = 0 ∧
  (∀ B ξ : ℝ, mterm B (((0 : ℤ) : ℝ) * ξ) = B) ∧
  (∀ (B ξ : ℝ) (h : ℤ), dZ ((h : ℝ) * ξ) = 0 → mterm B ((h : ℝ) * ξ) = B) ∧
  mterm 10 (1 / 4) = 4 ∧ mterm 3 (1 / 4) = 3 ∧ mterm 10 (7 / 2) = 2 ∧
  e (1 / 4) = Complex.I ∧ e (1 / 2) = -1 ∧ e 3 = 1 ∧
  (∀ (h k : symBox 1), (h : ℤ) = 1 → (k : ℤ) = -1 → Vmat (1 / 4) 1 1 h k = -Complex.I) ∧
  Fintype.card (symBox 2) = 5 ∧
  Reg.IsBound (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 ∧
  ¬ Reg.IsBound (1 : Matrix (Fin 2) (Fin 2) ℂ) (99 / 100)

/-- (i), line 767, second inequality, with the hypotheses of line 765 (`q` is the paper's
`⌈Y/L^{A_0}⌉`): for coprime `c`, `d ≥ 1`, real `q ≥ d`, `|ξ - c/d| ≤ 1/(dq)` and reals `A, B ≥ 0`,
`∑_{|h| ≤ 2A} min(B, ‖hξ‖⁻¹) ≤ 16 (A/d + 1)(B + d log 2d)`. -/
def SumBound : Prop :=
  ∀ (c : ℤ) (d : ℕ) (q ξ A B : ℝ), 1 ≤ d → Int.gcd c d = 1 → (d : ℝ) ≤ q →
    |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) → 0 ≤ A → 0 ≤ B →
    ∑ h ∈ symBox (2 * A), mterm B ((h : ℝ) * ξ) ≤
      16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))))

/-- Line 767, first inequality, for every real `ξ` and reals `A, B ≥ 0`:
`‖V‖² ≤ ∑_{|h| ≤ 2A} (2 min(B, ‖hξ‖⁻¹) + 1)`. -/
def GramBound : Prop :=
  ∀ (ξ A B : ℝ), 0 ≤ A → 0 ≤ B →
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (∑ h ∈ symBox (2 * A), (2 * mterm B ((h : ℝ) * ξ) + 1)))

/-- (ii), line 767 composed, the form line 769 uses: under the hypotheses of `SumBound`,
`‖V‖² ≤ 40 (A/d + 1)(B + d log 2d)`. -/
def NormBound : Prop :=
  ∀ (c : ℤ) (d : ℕ) (q ξ A B : ℝ), 1 ≤ d → Int.gcd c d = 1 → (d : ℝ) ≤ q →
    |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) → 0 ≤ A → 0 ≤ B →
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (40 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))))))

/-- The B3 root. -/
def Main : Prop := DefsPins ∧ SumBound ∧ GramBound ∧ NormBound

/-- The non-vacuity conditions at `(c, d, q, ξ, A, B)`: every hypothesis of `SumBound` and `NormBound`
holds, the sum is positive, `16 (A/d + 1)(B + d log 2d)` is strictly below the term count
`#{h : |h| ≤ 2A} · B`, and `40 (A/d + 1)(B + d log 2d)` is strictly below the Frobenius bound
`#{h : |h| ≤ A} · #{k : |k| ≤ B}` for `‖V‖²`. -/
def NonVacAt (c : ℤ) (d : ℕ) (q ξ A B : ℝ) : Prop :=
  (1 ≤ d ∧ Int.gcd c d = 1 ∧ (d : ℝ) ≤ q ∧ |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * q) ∧
    0 ≤ A ∧ 0 ≤ B) ∧
  0 < ∑ h ∈ symBox (2 * A), mterm B ((h : ℝ) * ξ) ∧
  16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) <
    ((symBox (2 * A)).card : ℝ) * B ∧
  40 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) <
    ((symBox A).card : ℝ) * ((symBox B).card : ℝ)

/-- Non-vacuity of B3 at the explicit instance `c = 1`, `d = 100`, `q = 100`, `ξ = 1/100`,
`A = 10⁴`, `B = 10⁶`. -/
def NonVac : Prop := NonVacAt 1 100 100 (1 / 100) 10000 1000000

end BoxB3
end


-- 原模块 PinsB3
section
/-! Proofs of `BoxB3.DefsPins` and `BoxB3.NonVac` against the frozen BoxB3.lean. -/

namespace BoxB3

open Matrix

lemma round_val (x : ℝ) (n : ℤ) (h1 : (n : ℝ) - 1 / 2 ≤ x) (h2 : x < n + 1 / 2) :
    round x = n := by
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

lemma dZ_val (x : ℝ) (n : ℤ) (h1 : (n : ℝ) - 1 / 2 ≤ x) (h2 : x < n + 1 / 2) :
    dZ x = |x - n| := by
  unfold dZ; rw [round_val x n h1 h2]

lemma mem_symBox (A : ℝ) (h : ℤ) : h ∈ symBox A ↔ |(h : ℝ)| ≤ A := by
  unfold symBox
  rw [Finset.mem_Icc, ← abs_le, ← Int.cast_abs, ← Int.le_floor]

lemma card_symBox_nat (n : ℕ) : (symBox (n : ℝ)).card = 2 * n + 1 := by
  unfold symBox
  rw [Int.floor_natCast, Int.card_Icc]
  omega

lemma mterm_nonneg (B x : ℝ) (hB : 0 ≤ B) : 0 ≤ mterm B x := by
  unfold mterm
  split_ifs with h
  · exact hB
  · exact le_min hB (inv_nonneg.mpr (abs_nonneg _))

lemma dZ_zero : dZ 0 = 0 := by
  unfold dZ; simp

lemma e_eq (x : ℝ) : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold e; congr 1; push_cast; ring

theorem defsPins : DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, mem_symBox, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
  · rw [dZ_val _ 1 (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
  · rw [dZ_val _ (-1) (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
  · rw [dZ_val _ 2 (by norm_num) (by norm_num)]; norm_num
  · have : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
    unfold symBox
    rw [show ⌊(5 / 2 : ℝ)⌋ = 2 by rw [Int.floor_eq_iff]; norm_num, Int.card_Icc]; rfl
  · have := card_symBox_nat 0; simpa using this
  · unfold symBox
    rw [show ⌊(-1 / 2 : ℝ)⌋ = -1 by rw [Int.floor_eq_iff]; norm_num, Int.card_Icc]; rfl
  · intro B ξ; unfold mterm; simp [dZ_zero]
  · intro B ξ h hz; unfold mterm; rw [ite_eq_left_iff]; intro hn; exact absurd hz hn
  · have hd : dZ (1 / 4) = 1 / 4 := by
      rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
    unfold mterm; rw [hd]; norm_num
  · have hd : dZ (1 / 4) = 1 / 4 := by
      rw [dZ_val _ 0 (by norm_num) (by norm_num)]; norm_num [abs_of_pos]
    unfold mterm; rw [hd]; norm_num
  · have hd : dZ (7 / 2) = 1 / 2 := by
      rw [dZ_val _ 4 (by norm_num) (by norm_num)]; norm_num [abs_of_neg]
    unfold mterm; rw [hd]; norm_num
  · rw [e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi, Real.sin_pi]; simp
  · unfold e
    have : 2 * Real.pi * Complex.I * ((3 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  · intro h k hh hk
    unfold Vmat
    rw [hh, hk, e_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : 2 * Real.pi * ((1 / 4 : ℝ) * ((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ)) = -(Real.pi / 2) := by
      push_cast; ring
    rw [this, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [Fintype.card_coe]
    have := card_symBox_nat 2; simpa using this
  · refine ⟨zero_le_one, fun x => ?_⟩
    rw [Matrix.one_mulVec]; simp
  · rintro ⟨-, hb⟩
    have := hb (fun _ => 1)
    simp [Reg.normSq, Matrix.one_mulVec] at this
    norm_num at this

lemma num1 (L : ℝ) (hL : L ≤ 199) :
    16 * ((10000 / 100 + 1) * (1000000 + 100 * L)) < 40001 * 1000000 := by
  nlinarith

lemma num2 (L : ℝ) (hL : L ≤ 199) :
    40 * ((10000 / 100 + 1) * (1000000 + 100 * L)) < 20001 * 2000001 := by
  nlinarith

theorem nonVac : NonVac := by
  unfold NonVac NonVacAt
  have hlog : Real.log (2 * ((100 : ℕ) : ℝ)) ≤ 199 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((100 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hlog0 : 0 ≤ Real.log (2 * ((100 : ℕ) : ℝ)) :=
    Real.log_nonneg (by norm_num)
  have c2A : (symBox (2 * 10000)).card = 40001 := by
    have := card_symBox_nat 20000
    rw [show (2 * 10000 : ℝ) = ((20000 : ℕ) : ℝ) by norm_num, this]
  have cA : (symBox 10000).card = 20001 := by
    have := card_symBox_nat 10000
    rw [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, this]
  have cB : (symBox 1000000).card = 2000001 := by
    have := card_symBox_nat 1000000
    rw [show (1000000 : ℝ) = ((1000000 : ℕ) : ℝ) by norm_num, this]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · norm_num
  · apply Finset.sum_pos'
    · intro i _; exact mterm_nonneg _ _ (by norm_num)
    · refine ⟨0, ?_, ?_⟩
      · rw [mem_symBox]; norm_num
      · unfold mterm; simp [dZ_zero]
  · rw [c2A]
    have := num1 _ hlog
    push_cast at this ⊢
    exact this
  · rw [cA, cB]
    have := num2 _ hlog
    push_cast at this ⊢
    exact this

end BoxB3
end


-- 原模块 MainB3
section
/-! The B3 root `BoxB3.Main` from the pieces `SumBound` (n13) and `GramBound` (n14).
`DefsPins` is `BoxB3.defsPins` of PinsB3.lean; `NormBound` is derived here from the two pieces:
the Gram sum is `2 * S + #symBox (2A) ≤ 32 F + 4A + 1 ≤ 40 F`, where
`F = (A/d + 1)(B + d log 2d) ≥ (A + d) log 2d ≥ (A + 1)/2`. -/

namespace BoxB3

open Matrix

lemma isBound_mono {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) {c c' : ℝ}
    (h : Reg.IsBound M c) (hcc : c ≤ c') : Reg.IsBound M c' := by
  obtain ⟨hc, hb⟩ := h
  refine ⟨le_trans hc hcc, fun x => ?_⟩
  have hx : 0 ≤ Reg.normSq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc Reg.normSq (M *ᵥ x) ≤ c ^ 2 * Reg.normSq x := hb x
    _ ≤ c' ^ 2 * Reg.normSq x := by
      apply mul_le_mul_of_nonneg_right _ hx
      exact pow_le_pow_left₀ hc hcc 2

lemma card_symBox_two_le (A : ℝ) (hA : 0 ≤ A) : ((symBox (2 * A)).card : ℝ) ≤ 4 * A + 1 := by
  unfold symBox
  rw [Int.card_Icc]
  have h0 : 0 ≤ ⌊2 * A⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ((⌊2 * A⌋ : ℤ) : ℝ) ≤ 2 * A := Int.floor_le _
  have e : ⌊2 * A⌋ + 1 - -⌊2 * A⌋ = 2 * ⌊2 * A⌋ + 1 := by ring
  have hnn : (0 : ℤ) ≤ 2 * ⌊2 * A⌋ + 1 := by omega
  have e2 : (((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℝ) = 2 * ((⌊2 * A⌋ : ℤ) : ℝ) + 1 := by
    have : (((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊2 * A⌋ + 1 := Int.toNat_of_nonneg hnn
    have h3 : ((((2 * ⌊2 * A⌋ + 1).toNat : ℕ) : ℤ) : ℝ) = (((2 * ⌊2 * A⌋ + 1 : ℤ)) : ℝ) := by
      rw [this]
    push_cast at h3
    exact h3
  rw [e, e2]
  linarith

theorem normBound_of (h1 : SumBound) (h2 : GramBound) : NormBound := by
  intro c d q ξ A B hd hcop hdq hξ hA hB
  have hG := h2 ξ A B hA hB
  apply isBound_mono _ hG
  apply Real.sqrt_le_sqrt
  have hS := h1 c d q ξ A B hd hcop hdq hξ hA hB
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc := card_symBox_two_le A hA
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlog : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hAd : 0 ≤ A / (d : ℝ) + 1 := by positivity
  have e1 : (A / (d : ℝ) + 1) * ((d : ℝ) * Real.log (2 * (d : ℝ))) =
      (A + (d : ℝ)) * Real.log (2 * (d : ℝ)) := by
    field_simp
  have e2 : (A / (d : ℝ) + 1) * ((d : ℝ) * Real.log (2 * (d : ℝ))) ≤
      (A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hAd
    linarith
  have e3 : (A + 1) * (1 / 2) ≤ (A + (d : ℝ)) * Real.log (2 * (d : ℝ)) := by
    apply mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- The B3 root from its two analytic pieces. -/
theorem main_of (h1 : SumBound) (h2 : GramBound) : Main :=
  ⟨defsPins, h1, h2, normBound_of h1 h2⟩

end BoxB3
end


-- 原模块 SumB3
section
/-! Proof of `BoxB3.SumBound` (node n13) with `C = 16`.

Write `ξ = c/d + β`; then `|β| ≤ 1/(dq) ≤ 1/d²`, so `(d - 1)|β| < 1/d`.
Cover `{h : |h| ≤ 2A} = [-m, m]` (`m = ⌊2A⌋`) by `nb = ⌊(2m + d)/d⌋ ≤ 4A/d + 1` blocks of `d`
consecutive integers. In the block `h = h₀ + j` (`0 ≤ j < d`) put `u = d h₀ β`, `F = ⌊u⌋` and
`k_j = ((h₀ + j)c + F) mod d`. Then `hξ ≡ (k_j + u - F)/d + jβ (mod 1)` with `0 ≤ u - F < 1` and
`|jβ| < 1/d`, so `‖hξ‖ > min(k_j, d - 1 - k_j)/d - 1/d`, and
`mterm B (hξ) ≤ wt k_j + wt (d - 1 - k_j)`, where `wt k = B` for `k ≤ 1` and `wt k = d/(k - 1)`
for `k ≥ 2`. Since `gcd(c, d) = 1`, `j ↦ k_j` is injective on `[0, d)`, so the block sum is
`≤ 2 ∑_{k<d} wt k ≤ 2 (2B + d H_d) ≤ 4B + 2d(1 + log d) ≤ 4(B + d log 2d)`
(`harmonic_le_one_add_log`, `log 2 > 1/2`). Finally
`nb · 4(B + d log 2d) ≤ 16 (A/d + 1)(B + d log 2d)`. -/

namespace BoxB3

open Finset

/-! ### The distance to the nearest integer -/

lemma dZ_le_abs (x : ℝ) (n : ℤ) : dZ x ≤ |x - n| := round_le x n

lemma dZ_int_add (n : ℤ) (x : ℝ) : dZ ((n : ℝ) + x) = dZ x := by
  unfold dZ
  rw [add_comm, round_add_intCast]
  push_cast
  ring_nf

lemma dZ_sub_abs_le (x e : ℝ) : dZ x - |e| ≤ dZ (x + e) := by
  have h1 : dZ x ≤ |x - ((round (x + e) : ℤ) : ℝ)| := dZ_le_abs x _
  have h2 : |x - ((round (x + e) : ℤ) : ℝ)| ≤
      |x - (x + e)| + |(x + e) - ((round (x + e) : ℤ) : ℝ)| := abs_sub_le _ _ _
  have h3 : |x - (x + e)| = |e| := by
    rw [show x - (x + e) = -e by ring, abs_neg]
  have h4 : dZ (x + e) = |(x + e) - ((round (x + e) : ℤ) : ℝ)| := rfl
  linarith

lemma dZ_ge_min (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : min y (1 - y) ≤ dZ y := by
  unfold dZ
  rcases le_or_gt (round y) 0 with h | h
  · have hr : ((round y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    calc min y (1 - y) ≤ y := min_le_left _ _
      _ ≤ y - ((round y : ℤ) : ℝ) := by linarith
      _ ≤ |y - ((round y : ℤ) : ℝ)| := le_abs_self _
  · have h' : (1 : ℤ) ≤ round y := by omega
    have hr : (1 : ℝ) ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast h'
    calc min y (1 - y) ≤ 1 - y := min_le_right _ _
      _ ≤ ((round y : ℤ) : ℝ) - y := by linarith
      _ ≤ |y - ((round y : ℤ) : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _

/-! ### The summand -/

lemma mterm_le_B (B x : ℝ) : mterm B x ≤ B := by
  unfold mterm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma mterm_le_of_le_dZ (B x t : ℝ) (ht : 0 < t) (htx : t ≤ dZ x) : mterm B x ≤ 1 / t := by
  have hx : 0 < dZ x := lt_of_lt_of_le ht htx
  unfold mterm
  rw [ite_eq_right (ne_of_gt hx)]
  calc min B (dZ x)⁻¹ ≤ (dZ x)⁻¹ := min_le_right _ _
    _ ≤ t⁻¹ := inv_anti₀ ht htx
    _ = 1 / t := (one_div t).symm

/-! ### Weights of the residues in one block -/

/-- `B` for `k ≤ 1`, and `D/(k - 1)` for `k ≥ 2`. -/
noncomputable def wt (B D : ℝ) (k : ℕ) : ℝ := if k ≤ 1 then B else D / ((k : ℝ) - 1)

lemma wt_nonneg (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (k : ℕ) : 0 ≤ wt B D k := by
  unfold wt
  split_ifs with h
  · exact hB
  · have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    exact div_nonneg hD (by linarith)

lemma sum_wt_two (B D : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 2), wt B D k = 2 * B + D * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    simp [wt]
    ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_range_succ, ih, harmonic_succ]
    have hw : wt B D (n + 2) = D / ((n : ℝ) + 1) := by
      unfold wt
      rw [ite_eq_right (by omega)]
      congr 1
      push_cast
      ring
    rw [hw]
    push_cast
    ring

/-! ### Residues in one block -/

/-- The residue in `[0, d)` of `(h₀ + j)c + F`. -/
def res (c : ℤ) (d : ℕ) (h0 F : ℤ) (j : ℕ) : ℕ := (((h0 + (j : ℤ)) * c + F) % (d : ℤ)).toNat

lemma res_cast (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (h0 F : ℤ) (j : ℕ) :
    ((res c d h0 F j : ℕ) : ℤ) = ((h0 + (j : ℤ)) * c + F) % (d : ℤ) := by
  unfold res
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  omega

lemma res_lt (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (h0 F : ℤ) (j : ℕ) : res c d h0 F j < d := by
  have h1 := res_cast c d hd h0 F j
  have h2 : ((h0 + (j : ℤ)) * c + F) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  omega

lemma res_injOn (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (hcop : Int.gcd c d = 1) (h0 F : ℤ) :
    Set.InjOn (res c d h0 F) (range d : Set ℕ) := by
  intro j1 hj1 j2 hj2 heq
  simp only [coe_range, Set.mem_Iio] at hj1 hj2
  have h1 : ((h0 + (j1 : ℤ)) * c + F) % (d : ℤ) = ((h0 + (j2 : ℤ)) * c + F) % (d : ℤ) := by
    rw [← res_cast c d hd h0 F j1, ← res_cast c d hd h0 F j2, heq]
  have hdvd0 : (d : ℤ) ∣ ((h0 + (j2 : ℤ)) * c + F) - ((h0 + (j1 : ℤ)) * c + F) :=
    Int.ModEq.dvd h1
  have e : ((h0 + (j2 : ℤ)) * c + F) - ((h0 + (j1 : ℤ)) * c + F) = c * ((j2 : ℤ) - (j1 : ℤ)) := by
    ring
  rw [e] at hdvd0
  have hcop' : IsCoprime (d : ℤ) c := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm
  have h2 : (d : ℤ) ∣ ((j2 : ℤ) - (j1 : ℤ)) := hcop'.dvd_of_dvd_mul_left hdvd0
  have h3 : |((j2 : ℤ) - (j1 : ℤ))| < (d : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
  omega

/-! ### The pointwise bound in one block -/

lemma pt_bound (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ)) (B : ℝ) (hB : 0 ≤ B) (h0 : ℤ) (j : ℕ) (hj : j < d) :
    mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) ≤
      wt B d (res c d h0 ⌊(d : ℝ) * (h0 : ℝ) * β⌋ j) +
      wt B d (d - 1 - res c d h0 ⌊(d : ℝ) * (h0 : ℝ) * β⌋ j) := by
  have hD0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (d : ℝ) * (h0 : ℝ) * β := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊u⌋ := ⟨_, rfl⟩
  rw [← hu, ← hF]
  have hu0 : 0 ≤ u - (F : ℝ) := by have := Int.floor_le u; rw [hF]; linarith
  have hu1 : u - (F : ℝ) < 1 := by have := Int.lt_floor_add_one u; rw [hF]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = res c d h0 F j := ⟨_, rfl⟩
  rw [← hk]
  have hkcast : ((k : ℕ) : ℤ) = ((h0 + (j : ℤ)) * c + F) % (d : ℤ) := by
    rw [hk]; exact res_cast c d hd h0 F j
  have hkd : k < d := by rw [hk]; exact res_lt c d hd h0 F j
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((h0 + (j : ℤ)) * c + F) / (d : ℤ) := ⟨_, rfl⟩
  have hNQ : ((h0 + (j : ℤ)) * c + F) % (d : ℤ) + (d : ℤ) * (((h0 + (j : ℤ)) * c + F) / (d : ℤ)) =
      (h0 + (j : ℤ)) * c + F := Int.emod_add_mul_ediv _ _
  rw [← hkcast, ← hQ] at hNQ
  have hNQR : (k : ℝ) + (d : ℝ) * (Q : ℝ) = ((h0 : ℝ) + (j : ℝ)) * (c : ℝ) + (F : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hNQ
    push_cast at this
    linarith
  -- position of `hξ` modulo 1
  have hkey : (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) =
      (Q : ℝ) + (((k : ℝ) + (u - F)) / (d : ℝ) + (j : ℝ) * β) := by
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hD0
    rw [hu]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hNQR
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkR : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
  have hjR : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
  have hy0 : 0 ≤ ((k : ℝ) + (u - F)) / (d : ℝ) := div_nonneg (by linarith) (le_of_lt hD0)
  have hy1 : ((k : ℝ) + (u - F)) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hD0]; linarith
  have hjβ : |(j : ℝ) * β| < 1 / (d : ℝ) := by
    rw [abs_mul, Nat.abs_cast]
    calc (j : ℝ) * |β| ≤ ((d : ℝ) - 1) * |β| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < 1 / (d : ℝ) := hβ
  have hdist : min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) - 1 / (d : ℝ)
      < dZ (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) := by
    rw [hkey, dZ_int_add]
    have h1 := dZ_sub_abs_le (((k : ℝ) + (u - F)) / (d : ℝ)) ((j : ℝ) * β)
    have h2 := dZ_ge_min (((k : ℝ) + (u - F)) / (d : ℝ)) hy0 hy1
    linarith
  have hya : (k : ℝ) / (d : ℝ) ≤ ((k : ℝ) + (u - F)) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hD0)
  have hyb : ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤ 1 - ((k : ℝ) + (u - F)) / (d : ℝ) := by
    have e : 1 - ((k : ℝ) + (u - F)) / (d : ℝ) = ((d : ℝ) - (k : ℝ) - (u - F)) / (d : ℝ) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hD0)
  have hbR : (((d - 1 - k : ℕ)) : ℝ) = (d : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  set x : ℝ := ((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β) with hx
  have hm := mterm_le_B B x
  have hwa := wt_nonneg B d hB (le_of_lt hD0) k
  have hwb := wt_nonneg B d hB (le_of_lt hD0) (d - 1 - k)
  by_cases hk1 : k ≤ 1
  · have : wt B d k = B := by unfold wt; rw [ite_eq_left hk1]
    linarith
  by_cases hb1 : d - 1 - k ≤ 1
  · have : wt B d (d - 1 - k) = B := by unfold wt; rw [ite_eq_left hb1]
    linarith
  have hwa' : wt B d k = (d : ℝ) / ((k : ℝ) - 1) := by unfold wt; rw [ite_eq_right hk1]
  have hwb' : wt B d (d - 1 - k) = (d : ℝ) / ((d : ℝ) - 1 - (k : ℝ) - 1) := by
    unfold wt; rw [ite_eq_right hb1, hbR]
  have ha2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hb2 : (2 : ℝ) ≤ (d : ℝ) - 1 - (k : ℝ) := by
    rw [← hbR]; exact_mod_cast (show 2 ≤ d - 1 - k by omega)
  rcases le_total (k : ℝ) ((d : ℝ) - 1 - (k : ℝ)) with hab | hab
  · have hmin : (k : ℝ) / (d : ℝ) ≤
        min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) := by
      apply le_min hya
      calc (k : ℝ) / (d : ℝ) ≤ ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) :=
            div_le_div_of_nonneg_right hab (le_of_lt hD0)
        _ ≤ _ := hyb
    have ht : 0 < ((k : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hD0
    have hle : ((k : ℝ) - 1) / (d : ℝ) ≤ dZ x := by
      have : ((k : ℝ) - 1) / (d : ℝ) = (k : ℝ) / (d : ℝ) - 1 / (d : ℝ) := by ring
      linarith
    have h5 := mterm_le_of_le_dZ B x _ ht hle
    rw [one_div_div] at h5
    linarith
  · have hmin : ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤
        min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) := by
      apply le_min _ hyb
      calc ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_right hab (le_of_lt hD0)
        _ ≤ _ := hya
    have ht : 0 < ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hD0
    have hle : ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) ≤ dZ x := by
      have : ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) =
          ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) - 1 / (d : ℝ) := by ring
      linarith
    have h5 := mterm_le_of_le_dZ B x _ ht hle
    rw [one_div_div] at h5
    linarith

/-! ### One block -/

lemma block (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (hcop : Int.gcd c d = 1) (β : ℝ)
    (hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ)) (B : ℝ) (hB : 0 ≤ B) (h0 : ℤ) :
    ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) ≤
      2 * ∑ k ∈ range d, wt B d k := by
  have hD0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊(d : ℝ) * (h0 : ℝ) * β⌋ := ⟨_, rfl⟩
  calc ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β))
      ≤ ∑ j ∈ range d, (wt B d (res c d h0 F j) + wt B d (d - 1 - res c d h0 F j)) := by
        apply sum_le_sum
        intro j hj
        rw [hF]
        exact pt_bound c d hd β hβ B hB h0 j (mem_range.mp hj)
    _ = ∑ k ∈ (range d).image (res c d h0 F), (wt B d k + wt B d (d - 1 - k)) := by
        rw [sum_image (res_injOn c d hd hcop h0 F)]
    _ ≤ ∑ k ∈ range d, (wt B d k + wt B d (d - 1 - k)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_image] at hk
          obtain ⟨j, _, rfl⟩ := hk
          exact mem_range.mpr (res_lt c d hd h0 F j)
        · intro k _ _
          exact add_nonneg (wt_nonneg B d hB hD0 k) (wt_nonneg B d hB hD0 _)
    _ = 2 * ∑ k ∈ range d, wt B d k := by
        rw [sum_add_distrib, sum_range_reflect (wt B (d : ℝ)) d]
        ring

/-! ### Covering `[-m, m]` by blocks -/

lemma blocks_sum (f : ℤ → ℝ) (d : ℕ) (K : ℝ) (hK : ∀ h0 : ℤ, ∑ j ∈ range d, f (h0 + (j : ℤ)) ≤ K)
    (a : ℤ) (n : ℕ) : ∑ i ∈ range (n * d), f (a + (i : ℤ)) ≤ (n : ℝ) * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * d = n * d + d by ring, sum_range_add]
    have h1 := hK (a + ((n * d : ℕ) : ℤ))
    have e : ∀ x ∈ range d, f (a + ((n * d + x : ℕ) : ℤ)) =
        f ((a + ((n * d : ℕ) : ℤ)) + (x : ℤ)) := by
      intro x _; congr 1; push_cast; ring
    rw [sum_congr rfl e]
    have e2 : ((n + 1 : ℕ) : ℝ) * K = (n : ℝ) * K + K := by push_cast; ring
    rw [e2]
    linarith

lemma icc_le_range (f : ℤ → ℝ) (hf : ∀ h, 0 ≤ f h) (m L : ℕ) (hL : 2 * m + 1 ≤ L) :
    ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), f h ≤ ∑ i ∈ range L, f (-(m : ℤ) + (i : ℤ)) := by
  have hsub : Icc (-(m : ℤ)) (m : ℤ) ⊆ (range L).image (fun i : ℕ => -(m : ℤ) + (i : ℤ)) := by
    intro h hh
    rw [mem_Icc] at hh
    rw [mem_image]
    refine ⟨(h + m).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · omega
  have hinj : Set.InjOn (fun i : ℕ => -(m : ℤ) + (i : ℤ)) (range L : Set ℕ) := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  calc ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), f h
      ≤ ∑ h ∈ (range L).image (fun i : ℕ => -(m : ℤ) + (i : ℤ)), f h :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
    _ = ∑ i ∈ range L, f (-(m : ℤ) + (i : ℤ)) := sum_image hinj

/-! ### The bound -/

theorem sumBound : SumBound := by
  intro c d q ξ A B hd hcop hdq hξ hA hB
  have hD1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ξ - (c : ℝ) / (d : ℝ) := ⟨_, rfl⟩
  have hξeq : ξ = (c : ℝ) / (d : ℝ) + β := by rw [hβdef]; ring
  rw [← hβdef] at hξ
  have hβ1 : |β| ≤ 1 / ((d : ℝ) * (d : ℝ)) := by
    calc |β| ≤ 1 / ((d : ℝ) * q) := hξ
      _ ≤ 1 / ((d : ℝ) * (d : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hdq (le_of_lt hD0)
  have hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ) := by
    calc ((d : ℝ) - 1) * |β| ≤ ((d : ℝ) - 1) * (1 / ((d : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hβ1 (by linarith)
      _ < 1 / (d : ℝ) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) hD0]
          nlinarith
  -- logarithms
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hD1
  have hlog2d : Real.log (2 * (d : ℝ)) = Real.log 2 + Real.log (d : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hD0)
  have h6 : (d : ℝ) * (1 / 2) ≤ (d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (le_of_lt hD0)
  have h7 : 0 ≤ (d : ℝ) * Real.log (d : ℝ) := mul_nonneg (le_of_lt hD0) hlogd
  have hW : (d : ℝ) * Real.log (2 * (d : ℝ)) = (d : ℝ) * Real.log 2 + (d : ℝ) * Real.log (d : ℝ) := by
    rw [hlog2d]; ring
  -- one block
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (B + (d : ℝ) * Real.log (2 * (d : ℝ))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hblock : ∀ h0 : ℤ, ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ξ) ≤ K := by
    intro h0
    rw [hξeq]
    have h1 := block c d hd hcop β hβ B hB h0
    have h2 : ∑ k ∈ range d, wt B d k ≤ ∑ k ∈ range (d + 2), wt B d k :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun k _ _ => wt_nonneg B d hB (le_of_lt hD0) k)
    have h3 := sum_wt_two B d d
    have h4 : (harmonic d : ℝ) ≤ 1 + Real.log (d : ℝ) := harmonic_le_one_add_log d
    have h5 : (d : ℝ) * (harmonic d : ℝ) ≤ (d : ℝ) * (1 + Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 (le_of_lt hD0)
    have h5' : (d : ℝ) * (1 + Real.log (d : ℝ)) = (d : ℝ) + (d : ℝ) * Real.log (d : ℝ) := by ring
    rw [hK, hW]
    linarith
  -- the box `[-m, m]`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌊2 * A⌋ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Int.floor_nonneg.mpr (by linarith)
  have hMle : (M : ℝ) ≤ 2 * A := by rw [hM]; exact Int.floor_le _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M.toNat := ⟨_, rfl⟩
  have hmM : ((m : ℕ) : ℤ) = M := by rw [hm]; exact Int.toNat_of_nonneg hM0
  have hmR : (m : ℝ) ≤ 2 * A := by
    have : ((m : ℤ) : ℝ) = (M : ℝ) := by rw [hmM]
    push_cast at this
    linarith
  have hbox : symBox (2 * A) = Icc (-(m : ℤ)) (m : ℤ) := by
    unfold symBox; rw [hmM, hM]
  -- the number of blocks
  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ, nb = (2 * m + d) / d := ⟨_, rfl⟩
  have hnb1 : nb * d ≤ 2 * m + d := by rw [hnb]; exact Nat.div_mul_le_self _ _
  have hnb2 : 2 * m + 1 ≤ nb * d := by
    have h1 := Nat.div_add_mod (2 * m + d) d
    have h2 := Nat.mod_lt (2 * m + d) (show 0 < d by omega)
    rw [← hnb] at h1
    obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (2 * m + d) % d := ⟨_, rfl⟩
    rw [← hr] at h1 h2
    rw [Nat.mul_comm nb d]
    omega
  have hnbR : (nb : ℝ) * (d : ℝ) ≤ 2 * (m : ℝ) + (d : ℝ) := by exact_mod_cast hnb1
  have hnbA : (nb : ℝ) ≤ 4 * (A / (d : ℝ) + 1) := by
    have e : 4 * (A / (d : ℝ) + 1) = (4 * A + 4 * (d : ℝ)) / (d : ℝ) := by field_simp
    rw [e, le_div_iff₀ hD0]
    linarith
  -- assemble
  rw [hbox]
  have hf : ∀ h : ℤ, 0 ≤ mterm B ((h : ℝ) * ξ) := fun h => mterm_nonneg B _ hB
  have step1 := icc_le_range (fun h : ℤ => mterm B ((h : ℝ) * ξ)) hf m (nb * d) hnb2
  have step2 := blocks_sum (fun h : ℤ => mterm B ((h : ℝ) * ξ)) d K hblock (-(m : ℤ)) nb
  have step3 : (nb : ℝ) * K ≤ 4 * (A / (d : ℝ) + 1) * K := mul_le_mul_of_nonneg_right hnbA hK0
  have step4 : 4 * (A / (d : ℝ) + 1) * K =
      16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) := by
    rw [hK]; ring
  linarith

end BoxB3
end


-- 原模块 GramSchur298
section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace BoxB3

lemma hermitian_norm_le_rows {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (G : ℝ) (hG : 0 ≤ G)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ G) : ‖M‖ ≤ G := by
  have hev : ∀ i, ‖(hM.eigenvalues i : ℂ)‖ ≤ G := by
    intro i
    have hspec : (hM.eigenvalues i : ℂ) ∈ spectrum ℂ M := by
      exact spectrum.algebraMap_mem ℂ (hM.eigenvalues_mem_spectrum_real i)
    have heig : Module.End.HasEigenvalue M.toLin' (hM.eigenvalues i : ℂ) := by
      apply Module.End.HasEigenvalue.of_mem_spectrum
      rwa [Matrix.spectrum_toLin']
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
    rw [mem_closedBall_iff_norm] at hk
    calc
      ‖(hM.eigenvalues i : ℂ)‖ ≤ ‖(hM.eigenvalues i : ℂ) - M k k‖ + ‖M k k‖ :=
        by simpa only [sub_add_cancel] using
          (norm_add_le ((hM.eigenvalues i : ℂ) - M k k) (M k k))
      _ ≤ (∑ j ∈ Finset.univ.erase k, ‖M k j‖) + ‖M k k‖ := add_le_add hk le_rfl
      _ = ∑ j, ‖M k j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ k)
      _ ≤ G := hrow k
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hG).2 hev

lemma bound_of_gram_rows {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) (G : ℝ) (hG : 0 ≤ G)
    (hrow : ∀ i, ∑ j, ‖(M * Mᴴ) i j‖ ≤ G) : Reg.IsBound M (Real.sqrt G) := by
  have hh : (M * Mᴴ).IsHermitian := by simp [Matrix.IsHermitian]
  have hn := hermitian_norm_le_rows (M * Mᴴ) hh G hG hrow
  have hsq : ‖M‖ ^ 2 ≤ G := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at he
    rw [he] at hn
    simpa only [pow_two] using hn
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  have hx := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg _))).2 hx
  rw [mul_pow] at hs
  calc
    Reg.normSq (M *ᵥ x) = ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    _ ≤ ‖M‖ ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := hs
    _ ≤ G * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (Real.sqrt G) ^ 2 * Reg.normSq x := by rw [Real.sq_sqrt hG, EuclideanSpace.norm_sq_eq]; rfl

end BoxB3
end


-- 原模块 GramGeom298
section
namespace BoxB3

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  simpa only [e, Complex.ofReal_intCast, mul_comm] using Complex.exp_int_mul_two_pi_mul_I n

lemma e_sub_int (x : ℝ) (n : ℤ) : e (x - n) = e x := by
  have hh := e_add (x - n) n
  rw [sub_add_cancel, e_int, mul_one] at hh
  exact hh.symm

lemma e_conj (x : ℝ) : star (e x) = e (-x) := by
  simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring

lemma e_mul_conj (x y : ℝ) : e x * star (e y) = e (x - y) := by
  rw [e_conj, ← e_add, sub_eq_add_neg]

lemma gram_mem_symBox (A : ℝ) (h : ℤ) : h ∈ symBox A ↔ |(h : ℝ)| ≤ A := by
  simp only [symBox, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have hh2 : (h : ℝ) ≤ A := (Int.le_floor.mp h2)
    have hh1 : (-(h : ℝ)) ≤ A := by
      exact_mod_cast (Int.le_floor.mp (by omega : -h ≤ ⌊A⌋))
    exact ⟨by linarith, hh2⟩
  · rintro ⟨h1, h2⟩
    have hh1 : -h ≤ ⌊A⌋ := Int.le_floor.mpr (by simpa using (show -(h : ℝ) ≤ A by linarith))
    exact ⟨by omega, Int.le_floor.mpr h2⟩

lemma card_symBox_le (B : ℝ) (hB : 0 ≤ B) : ((symBox B).card : ℝ) ≤ 2 * B + 1 := by
  have hf : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hn : 0 ≤ ⌊B⌋ + 1 - -⌊B⌋ := by omega
  have he : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = (⌊B⌋ : ℝ) + 1 - -(⌊B⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [symBox, Int.card_Icc, he]
  have hh := Int.floor_le B
  linarith

lemma gram_mterm_nonneg (B x : ℝ) (hB : 0 ≤ B) : 0 ≤ mterm B x := by
  unfold mterm dZ
  split_ifs
  · exact hB
  · exact le_min hB (inv_nonneg.mpr (abs_nonneg _))

lemma e_denom_lower (x : ℝ) : 4 * dZ x ≤ ‖e x - 1‖ := by
  let t := x - (round x : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hp : 0 < Real.pi := Real.pi_pos
  have hj := Real.mul_le_sin (x := Real.pi * |t|)
    (mul_nonneg hp.le (abs_nonneg t)) (by nlinarith)
  have hcalc : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [hcalc] at hj
  have hs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    by_cases h : 0 ≤ t
    · have hh : 0 ≤ Real.sin (Real.pi * t) := by
        simpa only [abs_of_nonneg h] using (le_trans (by positivity : 0 ≤ 2 * |t|) hj)
      simp only [abs_of_nonneg h, abs_of_nonneg hh]
    · have hh : Real.sin (Real.pi * t) ≤ 0 := by
        simp only [abs_of_nonpos (le_of_not_ge h), mul_neg, Real.sin_neg] at hj
        nlinarith [abs_nonneg t]
      rw [abs_of_nonpos (le_of_not_ge h), mul_neg, Real.sin_neg, abs_of_nonpos hh]
  rw [hs] at hj
  have he : e x = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [← e_sub_int x (round x)]
    dsimp [e, t]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)|
  linarith

lemma geom_identity (B x : ℝ) (hB : 0 ≤ B) :
    (∑ k ∈ symBox B, e ((k : ℝ) * x)) * (1 - e x) =
      e ((-⌊B⌋ : ℤ) * x) - e (((⌊B⌋ + 1 : ℤ) : ℝ) * x) := by
  have hf : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have he : (⌊B⌋.toNat : ℤ) = ⌊B⌋ := Int.toNat_of_nonneg hf
  have tel := Finset.sum_Ico_int_sub ⌊B⌋.toNat (fun k : ℤ => e ((k : ℝ) * x))
  rw [he] at tel
  calc
    _ = ∑ k ∈ symBox B, (e ((k : ℝ) * x) - e (((k + 1 : ℤ) : ℝ) * x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, e_add]
      ring
    _ = _ := by
      rw [symBox, Finset.sum_Icc_eq_sum_Ico_add _ (by omega), tel]
      ring

lemma geom_trivial (B x : ℝ) (hB : 0 ≤ B) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ 2 * B + 1 := by
  calc
    _ ≤ ∑ k ∈ symBox B, ‖e ((k : ℝ) * x)‖ := norm_sum_le _ _
    _ = ((symBox B).card : ℝ) := by simp only [e_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := card_symBox_le B hB

lemma geom_recip (B x : ℝ) (hB : 0 ≤ B) (hx : dZ x ≠ 0) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ (dZ x)⁻¹ := by
  have hd : 0 < dZ x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
  have hh := congrArg norm (geom_identity B x hB)
  rw [norm_mul, norm_sub_rev (1 : ℂ) (e x)] at hh
  have hnum : ‖e ((-⌊B⌋ : ℤ) * x) - e (((⌊B⌋ + 1 : ℤ) : ℝ) * x)‖ ≤ 2 := by
    calc
      _ ≤ ‖e ((-⌊B⌋ : ℤ) * x)‖ + ‖e (((⌊B⌋ + 1 : ℤ) : ℝ) * x)‖ := norm_sub_le _ _
      _ = 2 := by rw [e_norm, e_norm]; norm_num
  have hlow := e_denom_lower x
  have hprod : ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ * dZ x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hlow (norm_nonneg (∑ k ∈ symBox B, e ((k : ℝ) * x)))
    nlinarith
  rw [← one_div]
  exact (le_div_iff₀ hd).2 hprod

lemma geom_mterm (B x : ℝ) (hB : 0 ≤ B) :
    ‖∑ k ∈ symBox B, e ((k : ℝ) * x)‖ ≤ 2 * mterm B x + 1 := by
  by_cases hx : dZ x = 0
  · simpa only [mterm, ite_eq_left hx] using geom_trivial B x hB
  · rw [mterm, ite_eq_right hx]
    by_cases hb : B ≤ (dZ x)⁻¹
    · rw [min_eq_left hb]
      exact geom_trivial B x hB
    · rw [min_eq_right (le_of_not_ge hb)]
      have hh := geom_recip B x hB hx
      have hn : 0 ≤ (dZ x)⁻¹ := inv_nonneg.mpr (abs_nonneg _)
      linarith

end BoxB3
end


-- 原模块 GramBound298
section
open Matrix
namespace BoxB3

lemma gram_entry (ξ A B : ℝ) (h j : symBox A) :
    (Vmat ξ A B * (Vmat ξ A B)ᴴ) h j =
      ∑ k ∈ symBox B, e ((k : ℝ) * (((h : ℤ) - (j : ℤ) : ℤ) : ℝ) * ξ) := by
  rw [Finset.sum_subtype (symBox B) (fun _ => Iff.rfl)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vmat, e_mul_conj]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  push_cast
  ring

lemma difference_mem (A : ℝ) (h j : symBox A) :
    (h : ℤ) - (j : ℤ) ∈ symBox (2 * A) := by
  have hh := (gram_mem_symBox A (h : ℤ)).1 h.property
  have hj := (gram_mem_symBox A (j : ℤ)).1 j.property
  rw [gram_mem_symBox, abs_le]
  rw [abs_le] at hh hj
  push_cast
  constructor <;> linarith

lemma gram_rows (ξ A B : ℝ) (hB : 0 ≤ B) (h : symBox A) :
    ∑ j, ‖(Vmat ξ A B * (Vmat ξ A B)ᴴ) h j‖ ≤
      ∑ m ∈ symBox (2 * A), (2 * mterm B ((m : ℝ) * ξ) + 1) := by
  apply Finset.sum_le_sum_of_injOn (fun j : symBox A => (h : ℤ) - (j : ℤ))
  · intro a ha b hb he
    apply Subtype.ext
    dsimp at he
    omega
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact difference_mem A h j
  · intro j hj
    rw [gram_entry]
    have hg := geom_mterm B ((((h : ℤ) - (j : ℤ) : ℤ) : ℝ) * ξ) hB
    simpa only [mul_assoc] using hg
  · intro m hm hnot
    have hn := gram_mterm_nonneg B ((m : ℝ) * ξ) hB
    linarith

lemma gramBound_all_A (ξ A B : ℝ) (hB : 0 ≤ B) :
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (∑ h ∈ symBox (2 * A), (2 * mterm B ((h : ℝ) * ξ) + 1))) := by
  classical
  apply bound_of_gram_rows
  · apply Finset.sum_nonneg
    intro m hm
    have hn := gram_mterm_nonneg B ((m : ℝ) * ξ) hB
    linarith
  · exact gram_rows ξ A B hB

theorem gramBound_proof : GramBound := by
  intro ξ A B _ hB
  exact gramBound_all_A ξ A B hB

end BoxB3
end


-- 原模块 BoxB2
section
/-!
# B2 of Box: the comparison bounds of lem:dirty for nonempty masks, frozen statements

the paper line 810, from "If I ≠ ∅" to the end of the paragraph "Comparison", together with the
mirror statement for `Bk^comp` announced in lem:dirty (line 793). Imports the frozen `DirtyT4` of
Dirty by name (byte-identical, sha256 29b04f1c...), and through it `DirtyDefs`, `DirtyGen`,
`RegDefs` and `CountDefs`. Nothing frozen there is restated here. No proofs.

* `CxB2 K v0 Ct Cc = 64 Cc (Ct + 16)^2 max(1, v0⁻¹)^K` is the constant. It depends only on `K`, `v0`,
 `Ct` and `Cc`.
* `B2Col` is the weighted column-sum bound (`F^comp`, line 777) of the comparison matrix
 `M_B^{St,I}` for `I ≠ ∅`, and `B2Row` the weighted row-sum bound (`Bk^comp`) for `St ≠ ∅`.
 Each is the corresponding named hypothesis of `Dirty.DirtyNorm`, written in exactly the form that
 `DirtyNorm` takes, with `Cx := CxB2 X.K v0 Ct Cc`. Their hypotheses are the ones from `DirtyNorm`'s
 list that the bound needs, with `good → Test1` (the first test (4.14), line 655) in place of
 `good → Test2`. The goodness predicate is otherwise arbitrary; the paper's `Good X k` is one.
* `B2 = B2Col ∧ B2Row`.
* `B2NonVac` asks for an instance with the paper's `Good X k` and the paper's comparison coefficient
 `cmpM1`. Every hypothesis of `B2Col` and `B2Row` must hold there, and some weighted column sum with
 `I ≠ ∅` and some weighted row sum with `St ≠ ∅` of the comparison matrix must be nonzero.
* `B2Pins` pins values of `CxB2`.
-/

namespace BoxB2

open Reg Count Dirty

/-- The constant of B2: `Cx = 64 Cc (Ct + 16)^2 max(1, v0⁻¹)^K`. -/
noncomputable def CxB2 (K : ℕ) (v0 Ct Cc : ℝ) : ℝ :=
  64 * Cc * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ K

/-- Line 810, "If I ≠ ∅": `F^comp ≤ Cx B^K L^{3A_0} (f^{-1} + Y^{-0.1})`. This is the first named
hypothesis of `Dirty.DirtyNorm`, verbatim, with `Cx = CxB2 X.K v0 Ct Cc`, for every goodness predicate
that implies the first test. -/
def B2Col : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ s, good s → Test1 X k s) → 1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ,
    ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))

/-- The mirror, `Bk^comp ≤ Cx B^K L^{3A_0} (f^{-1} + Y^{-0.1})` for `St ≠ ∅` (lem:dirty, line 793;
"the sum for Bk is the mirror image", line 784). This is the second named hypothesis of
`Dirty.DirtyNorm`, verbatim, with `Cx = CxB2 X.K v0 Ct Cc`. -/
def B2Row : Prop :=
  ∀ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (good : State (setup X) → Prop),
    BandHyp X → 0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ s, good s → Test1 X k s) → 1 ≤ k.Y → 0 ≤ Ct →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) →
    ∀ B : ℕ,
    ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) B,
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))

/-- B2 root: both comparison bounds. -/
def B2 : Prop := B2Col ∧ B2Row

/-- Non-vacuity of B2 on the paper's comparison matrix: data with the paper's comparison coefficient
`k.cmp = cmpM1 L A0 k.Y` and the paper's goodness `Good X k`, satisfying every hypothesis of `B2Col`
and `B2Row`, together with a dirty mask pair `St, I`, both nonempty, at which a weighted column sum and a
weighted row sum of `M_B^{St,I}` with the comparison kernel are nonzero. -/
def B2NonVac : Prop :=
  ∃ (X : Data) (k : Kern) (f v0 L A0 Cc Ct : ℝ) (B : ℕ),
    k.cmp = cmpM1 L A0 k.Y ∧
    BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ s, Good X k s → Test1 X k s) ∧ 1 ≤ k.Y ∧ 0 ≤ Ct ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) ∧
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y) ∧
    ∃ (St I : Finset (Fin X.K)) (s t : QuadB (setup X) B), St.Nonempty ∧ I.Nonempty ∧
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) t ≠ 0 ∧
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I B) s ≠ 0

/-- Pins: values of `CxB2`, including `max 1 v0⁻¹ = 1` for `v0 ≥ 1` and the empty power at `K = 0`. -/
def B2Pins : Prop :=
  CxB2 1 (1 / 100) 4 4 = 10240000 ∧ CxB2 0 (1 / 100) 4 4 = 102400 ∧
  CxB2 3 (1 / 2) 0 1 = 131072 ∧ CxB2 2 2 0 1 = 16384 ∧ CxB2 5 (1 / 3) 1 0 = 0

end BoxB2
end


-- 原模块 B2Root
section
/-! The B2 root (n25) from its two frozen halves, B2Col (n23) and B2Row (n24). -/

theorem BoxB2.b2_of_halves (h1 : BoxB2.B2Col) (h2 : BoxB2.B2Row) : BoxB2.B2 := ⟨h1, h2⟩
end


-- 原模块 B2Pieces
section
/-!
# Pieces of B2Col (Box), frozen statements

Imports the frozen `BoxB2` (sha256 c3143818...) by name, and through it `DirtyT4`, `DirtyDefs`,
`DirtyGen`, `RegDefs` and `CountDefs`. No new definitions and no proofs: every object below is a frozen
definition of those files, written out in place.

Plan of B2Col (the paper line 810, "If I ≠ ∅"; PRICING.md; COUNT_PROOF.md; node n28). Fix the column
`t = (z', G', E', λ')`. A row `s` with a nonzero entry is joined to `t`, so it has a key: its omission tuple
`a` (the sites of `G' \ G`, one in each band, all in `G'`) and its arrival tuple `b` (the sites of `G \ G'`,
one in each band).
* `ColReduce` (piece c): `colW(t) ≤ H · N0 · W(t)`, where `H` bounds `|Ψ^comp|`, `N0` bounds every line
 count of `CountLine`'s form at primes `p ≥ f`, and `W(t)` is the total key weight
 `∑_{(a,b)} [b_i ∈ E' for all i ∈ I] (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i)`.
* `CountLine` (piece a, n28 in Lean form): each line count is at most
 `8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1`.
* `WeightBound` (piece b): `W(t) ≤ B^K max(1, v0⁻¹)^K` when `|E'| ≤ B` and `I ≠ ∅`. This contains the
 omission average (`(J+1)^K` omission tuples, each of weight `(J+1)^{-K}`) and the arrival sum
 (`≤ B / V_i` for `i ∈ I`, `≤ 1` for `i ∉ I`).
B2Col follows from the three with `H = Cc L^{3A0}/Y`, `T = Ct Y`,
`N0 = 8 (Ct+16)² Y (f⁻¹ + Y^{-0.1})`, by real arithmetic only.
-/

namespace B2Pieces

open Reg Count Dirty

open Classical in
/-- Piece (a): the count lemma n28 in Lean form (the paper line 810; PRICING.md item 4; COUNT_PROOF.md).
Let `z_*` be a position of `X.Zz` with its chosen companion, so `r_z X.W z_* = τ(w_{z_*})/τ(z_*)`. Let
`D ≥ 1` and `p` be naturals with `p` prime and `p ∤ D`, and let `Y ≥ 1`, `Ct ≥ 0` be reals. If the
fixed-`D` clause of the first test (4.14) holds at `r_z` (`‖ℓ D r_z‖ > Y^{-0.7}` for `1 ≤ ℓ ≤ Y^{0.2}`), then
for every `λ ∈ P^1(F_p)` (in the `lineP` chart)
`#{z ∈ Zz : D ∣ det(z_*, z), |det(z_*, z)/D| ≤ Ct Y, [z]_p = λ} ≤ 8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1`. -/
def CountLine : Prop :=
  ∀ (X : Data) (zs : X.Zz.Pos) (Dd p : ℕ) (Y Ct : ℝ) (lam : Option (ZMod p)),
    1 ≤ Dd → 1 ≤ Y → 0 ≤ Ct → p.Prime → ¬ p ∣ Dd →
    (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Y ^ (0.2 : ℝ) →
      Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
    (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
        |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * Y ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤
      8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1

open Classical in
/-- Piece (b): the weight bound with the omission average (the paper line 784; PRICING.md item 5).
For a state `t`, a set `E` of at most `B` sites, `I ≠ ∅` and `0 < v0 ≤ V_i` for every band: the total key
weight, summed over omission tuples `a` (one site of `G_t` in each band) and arrival tuples `b` (one site in
each band), of `(J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i)` when `b_i ∈ E` for every `i ∈ I`, and `0` otherwise,
is at most `B^K max(1, v0⁻¹)^K`. -/
def WeightBound : Prop :=
  ∀ (X : Data) (v0 : ℝ) (B : ℕ) (I : Finset (Fin X.K)) (E : Finset (setup X).S)
    (t : State (setup X)),
    0 < v0 → (∀ i, v0 ≤ Vb X i) → E.card ≤ B → I.Nonempty →
    (∑ c : ((i : Fin X.K) → {p : (setup X).S // p ∈ grp t ∧ (setup X).band p = i}) ×
        ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}),
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
      else 0) ≤
      (B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K

open Classical in
/-- Piece (c): the weighted column sum of the comparison matrix reduced to line counts and key weights
(the paper lines 655, 661, 722-728, 777-784, 810; PRICING.md items 1-3). For every goodness predicate
implying the first test: if `|Ψ^comp| ≤ H` and `Ψ^comp ≠ 0 → |det(z,z')/D| ≤ T` everywhere, and `N0 ≥ 0`
bounds every line count `#{z ∈ Zz : D ∣ det(z_*, z), |det(z_*, z)/D| ≤ T, [z]_p = λ}` at a position `z_*`, a
natural `D ≥ 1` and a prime `p ∤ D` with `f ≤ p` for which the fixed-`D` clause of the first test holds at
`r_{z_*}`, then for `I ≠ ∅` and every column `t`, `colW(t) ≤ H · N0 · W(t)` with `W(t)` the total key weight
of `WeightBound` at the state of `t` and `E = E_t` (the excited set of `t`). Only `BandHyp` and
`log f ≤ w_i` are used about the bands: they give `p ∤ D` and `f ≤ p` for `p = b_{i_*}`, `i_* ∈ I`. -/
def ColReduce : Prop :=
  ∀ (X : Data) (k : Kern) (good : State (setup X) → Prop) (f H T N0 : ℝ),
    BandHyp X → (∀ i, Real.log f ≤ X.w i) → (∀ s, good s → Test1 X k s) → 0 ≤ N0 →
    (∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H) →
    (∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ T) →
    (∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤ N0) →
    ∀ (B : ℕ) (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) B,
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t ≤
        H * N0 *
          ∑ c : ((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
              ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}),
            if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
              (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
                ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
            else 0

end B2Pieces
end


-- 原模块 B2ColRoot
section
/-!
`BoxB2.B2Col` (n23) from its three frozen pieces in `B2Pieces.lean`:
`CountLine` (piece a), `WeightBound` (piece b) and `ColReduce` (piece c). Real arithmetic only:
`H = Cc L^{3A0}/Y`, `T = Ct Y`, `N0 = 8 (Ct+16)² Y (f⁻¹ + Y^{-0.1})`; the count bound of piece (a) is at
most `N0` for primes `p ≥ f ≥ 1` (`bridge`), and `H · N0 · B^K max(1,v0⁻¹)^K` is `8/64` of the frozen bound.
-/

namespace B2Pieces
namespace ColRoot

open Reg Count Dirty BoxB2

/-- `8R²Y/p + 2RY^{0.8} + 1 ≤ 8R²Y(f⁻¹ + Y^{-0.1})` for `R = Ct+16`, `Ct ≥ 0`, `Y ≥ 1`, `1 ≤ f ≤ p`. -/
theorem bridge (Ct Y f : ℝ) (p : ℕ) (hCt : 0 ≤ Ct) (hY : 1 ≤ Y) (hf : 1 ≤ f) (hfp : f ≤ p) :
    8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 ≤
      8 * (Ct + 16) ^ 2 * Y * (f⁻¹ + Y ^ (-(0.1 : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hf0 : 0 < f := by linarith
  have h89 : Y ^ (0.8 : ℝ) ≤ Y ^ (0.9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have h19 : (1 : ℝ) ≤ Y ^ (0.9 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hYY : Y * Y ^ (-(0.1 : ℝ)) = Y ^ (0.9 : ℝ) := by
    rw [show (0.9 : ℝ) = 1 + (-(0.1 : ℝ)) by norm_num, Real.rpow_add hY0, Real.rpow_one]
  have hpf : Y / p ≤ Y / f := div_le_div_of_nonneg_left hY0.le hf0 hfp
  have hR : (0 : ℝ) ≤ 8 * (Ct + 16) ^ 2 := by positivity
  have h1 : 8 * (Ct + 16) ^ 2 * Y / p ≤ 8 * (Ct + 16) ^ 2 * Y * f⁻¹ := by
    rw [mul_div_assoc, mul_assoc (8 * (Ct + 16) ^ 2), ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpf hR
  have hA : 2 * (Ct + 16) * Y ^ (0.8 : ℝ) ≤ 2 * (Ct + 16) * Y ^ (0.9 : ℝ) :=
    mul_le_mul_of_nonneg_left h89 (by linarith)
  have hB : (0 : ℝ) ≤ (8 * (Ct + 16) ^ 2 - 2 * (Ct + 16) - 1) * Y ^ (0.9 : ℝ) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h2 : 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 ≤ 8 * (Ct + 16) ^ 2 * Y ^ (0.9 : ℝ) := by
    nlinarith
  calc 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1
      = 8 * (Ct + 16) ^ 2 * Y / p + (2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1) := by ring
    _ ≤ 8 * (Ct + 16) ^ 2 * Y * f⁻¹ + 8 * (Ct + 16) ^ 2 * Y ^ (0.9 : ℝ) := add_le_add h1 h2
    _ = 8 * (Ct + 16) ^ 2 * Y * (f⁻¹ + Y ^ (-(0.1 : ℝ))) := by rw [← hYY]; ring

/-- B2Col from the three pieces. -/
theorem b2Col (ha : CountLine) (hb : WeightBound) (hc : ColReduce) : B2Col := by
  intro X k f v0 L A0 Cc Ct good hBand hv0 hV hf hw hgood hY hCt hnorm hsupp B St I hI t
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hH : 0 ≤ Cc * L ^ (3 * A0) / k.Y :=
    (norm_nonneg (PsiComp k e1 e1 1 1 1)).trans (hnorm e1 e1 1 1 1)
  have hC : 0 ≤ Cc * L ^ (3 * A0) := by
    have h := (le_div_iff₀ hY0).mp hH
    simpa using h
  have hfac : 0 ≤ f⁻¹ + k.Y ^ (-(0.1 : ℝ)) := by
    have h1 : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hY0 _
    have h2 : 0 ≤ f⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have hN0 : 0 ≤ 8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by positivity
  have hcount : ∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * k.Y ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤
        8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
    intro zs Dd p lam hD hp hpD hfp hcl
    exact (ha X zs Dd p k.Y Ct lam hD hY hCt hp hpD hcl).trans (bridge Ct k.Y f p hCt hY hf hfp)
  have h1 := hc X k good f (Cc * L ^ (3 * A0) / k.Y) (Ct * k.Y)
    (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) hBand hw hgood hN0 hnorm hsupp
    hcount B St I hI t
  have h2 := hb X v0 B I (exc t.1) t.1.1.1 hv0 hV t.2 hI
  have hfinal : ∀ W : ℝ, W ≤ (B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K →
      Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) * W ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
    intro W hW
    have hP : 0 ≤ (Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
        (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
      have hm : 0 ≤ max 1 v0⁻¹ := le_trans zero_le_one (le_max_left _ _)
      have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg (Ct + 16)))
        (pow_nonneg hm X.K)) (pow_nonneg hB0 X.K)) hfac
      exact this
    calc Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) * W
        ≤ Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) *
            ((B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hH hN0)
      _ = 8 * ((Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
            (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) := by
          field_simp
      _ ≤ 64 * ((Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
            (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) := by linarith
      _ = CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
          unfold CxB2
          ring
  exact h1.trans (hfinal _ h2)

end ColRoot
end B2Pieces
end


-- 原模块 B2RowMirror
section
/-!
`BoxB2.B2Row` (n24) from `BoxB2.B2Col` (n23) by the mirror (the paper line 784,
"the sum for Bk is the mirror image"). Reuses, unchanged, Dirty's `CompMirror274.lean`
(sha256 359b203c..., the proof file of its CompBk0 node): `reverse k` keeps `Y`, `d0`, `η` and sets
`ψ1(x) := ψ1(-x)`, `cmp(j) := cmp(-j)`, so `PsiComp (reverse k) z z' D a b = PsiComp k z' z D b a`, and
`M^{I,St}_{reverse k}(t, s) = M^{St,I}_k(s, t)`. The row sum at `s` of `M^{St,I}_k` is then the column sum at
`s` of `M^{I,St}_{reverse k}`, and every hypothesis of B2Col transfers to `reverse k` (the first test reads
only `Y` and `d0`, which `reverse` keeps).
-/

namespace B2Pieces
namespace RowMirror

open Reg Count Dirty BoxB2 Dirty.CompMirror274

theorem b2Row (hC : B2Col) : B2Row := by
  intro X k f v0 L A0 Cc Ct good hBand hv0 hV hf hw hgood hY hCt hnorm hsupp B St I hSt s
  have hn : ∀ (z z' : Vec) (D a b : ℕ),
      ‖PsiComp (reverse k) z z' D a b‖ ≤ Cc * L ^ (3 * A0) / (reverse k).Y := by
    intro z z' D a b
    rw [psi_reverse]
    exact hnorm z' z D b a
  have ht : ∀ (z z' : Vec) (D a b : ℕ),
      PsiComp (reverse k) z z' D a b ≠ 0 →
        |((det z z' / D : ℤ) : ℝ)| ≤ Ct * (reverse k).Y := by
    intro z z' D a b hh
    have hd : (D : ℤ) ∣ det z z' := by
      by_contra hd
      exact hh (by simp [PsiComp, env, hd])
    rw [psi_reverse] at hh
    have h := hsupp z' z D b a hh
    simpa only [det_reverse z z', Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg, reverse] using h
  have hg : ∀ s, good s → Test1 X (reverse k) s := fun s hs => hgood s hs
  have hb := hC X (reverse k) f v0 L A0 Cc Ct good hBand hv0 hV hf hw hg hY hCt hn ht B I St hSt s
  have he : colW (setup X)
      (MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I St B) s =
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s := by
    unfold colW rowW
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun v : ℂ => ‖v‖ * (gw (setup X) t.1 / gw (setup X) s.1))
      (reverse_MB X k good St I B s t)
  rw [he] at hb
  exact hb

end RowMirror
end B2Pieces
end


-- 原模块 CountLineProof
section
/-!
The counting core of `B2Pieces.CountLine` (n42), in the coordinates
`(ℓ, h)` of COUNT_PROOF.md: a finite set `V` of integer pairs whose images
`T v = (v.1/Y, v.2 + v.1 α)` lie in `K = [-Ct, Ct] × [1/16, 16]`, whose pairwise determinants are
divisible by `p`, and such that every nonzero integer pair has `‖T x‖_∞ ≥ Y^{-0.8}`, has at most
`8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1` elements.

The argument is COUNT_PROOF.md's line count with the sublattice replaced by the difference set of `V`:
`u` is a difference `v - v'` of two distinct elements of `V` with `‖T u‖_∞ = μ` least among all such
differences. Every `v ∈ V` has `p ∣ det(u, v)` and `|det(u, v)| ≤ μ (Ct+16) Y`, so `det(u,v)/p` takes at
most `2 μ (Ct+16) Y/p + 1` values. Two distinct elements with the same `det(u, ·)` differ by a vector
parallel to `u`, whose `T`-image has sup norm `≥ μ` attained in the coordinate where `T u` attains
its sup norm; so in that coordinate their images are `μ`-separated inside an interval of length
`≤ 2 (Ct+16)`. The map `v ↦ (det(u,v)/p, ⌊c(v)/μ⌋₊)` is therefore injective.
-/

namespace CountLineProof

open Count

theorem det_sub_left (a b v : Vec) : det (a - b) v = det a v - det b v := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

theorem det_sub_right (u a b : Vec) : det u (a - b) = det u a - det u b := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- Two nonnegative reals with the same natural floor differ by less than one. -/
theorem abs_sub_lt_one_of_floor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) :
    |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- The basic identity `u.1 (d.2 + d.1 α) = d.1 (u.2 + u.1 α)` when `det u d = 0`. -/
theorem par_key (α : ℝ) (u d : Vec) (hdet : det u d = 0) :
    |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| = |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| := by
  have hd : (u.1 : ℝ) * d.2 = u.2 * d.1 := by
    have h0 : ((det u d : ℤ) : ℝ) = 0 := by rw [hdet]; simp
    simp only [det, Int.cast_sub, Int.cast_mul] at h0
    linarith
  have key : (u.1 : ℝ) * ((d.2 : ℝ) + d.1 * α) = (d.1 : ℝ) * ((u.2 : ℝ) + u.1 * α) := by
    linear_combination hd
  rw [← abs_mul, ← abs_mul, key]

/-- If `T u` attains its sup norm in the first coordinate and `det u d = 0`, so does `T d`. -/
theorem par1 (Y α : ℝ) (hY : 0 < Y) (u d : Vec)
    (hu : |(u.2 : ℝ) + u.1 * α| ≤ |(u.1 : ℝ)| / Y) (hu0 : 0 < |(u.1 : ℝ)| / Y)
    (hdet : det u d = 0) :
    |(d.2 : ℝ) + d.1 * α| ≤ |(d.1 : ℝ)| / Y := by
  have hu1 : 0 < |(u.1 : ℝ)| := by
    have h := (lt_div_iff₀ hY).mp hu0
    linarith
  have e1 := par_key α u d hdet
  have e2 : |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤ |(d.1 : ℝ)| * (|(u.1 : ℝ)| / Y) :=
    mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have e3 : |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| ≤ |(u.1 : ℝ)| * (|(d.1 : ℝ)| / Y) := by
    rw [e1]
    calc |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤ |(d.1 : ℝ)| * (|(u.1 : ℝ)| / Y) := e2
      _ = |(u.1 : ℝ)| * (|(d.1 : ℝ)| / Y) := by ring
  exact le_of_mul_le_mul_left e3 hu1

/-- If `T u` attains its sup norm in the second coordinate and `det u d = 0`, so does `T d`. -/
theorem par2 (Y α : ℝ) (hY : 0 < Y) (u d : Vec)
    (hu : |(u.1 : ℝ)| / Y ≤ |(u.2 : ℝ) + u.1 * α|) (hu0 : 0 < |(u.2 : ℝ) + u.1 * α|)
    (hdet : det u d = 0) :
    |(d.1 : ℝ)| / Y ≤ |(d.2 : ℝ) + d.1 * α| := by
  have e1 := par_key α u d hdet
  have hu' : |(u.1 : ℝ)| ≤ Y * |(u.2 : ℝ) + u.1 * α| := by
    rw [div_le_iff₀ hY] at hu; linarith
  have e3 : |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤
      (Y * |(d.2 : ℝ) + d.1 * α|) * |(u.2 : ℝ) + u.1 * α| := by
    calc |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| = |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| := e1.symm
      _ ≤ (Y * |(u.2 : ℝ) + u.1 * α|) * |(d.2 : ℝ) + d.1 * α| :=
          mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
      _ = (Y * |(d.2 : ℝ) + d.1 * α|) * |(u.2 : ℝ) + u.1 * α| := by ring
  have e4 : |(d.1 : ℝ)| ≤ Y * |(d.2 : ℝ) + d.1 * α| := le_of_mul_le_mul_right e3 hu0
  rw [div_le_iff₀ hY]; linarith

/-- The injection count: values `det(u,v)/p` in `[-B/p, B/p]` and `μ`-separated coordinates
in `[0, L]` on each fibre give `#V ≤ (2 B/p + 1)(L/μ + 1)`. -/
theorem inj_count (V : Finset Vec) (u : Vec) (c : Vec → ℝ) (p : ℕ) (hp : 0 < p) (B L μ : ℝ)
    (hμ : 0 < μ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ v ∈ V, 0 ≤ c v ∧ c v ≤ L)
    (hdvd : ∀ v ∈ V, (p : ℤ) ∣ det u v)
    (hdb : ∀ v ∈ V, |((det u v : ℤ) : ℝ)| ≤ B)
    (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → det u (v - v') = 0 → μ ≤ |c v - c v'|) :
    (V.card : ℝ) ≤ (2 * (B / p) + 1) * (L / μ + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set M : ℤ := ⌊B / p⌋ with hM
  set K : ℕ := ⌊L / μ⌋₊ with hK
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (div_nonneg hB hp0.le)
  let g : Vec → ℤ × ℕ := fun v => (det u v / (p : ℤ), ⌊c v / μ⌋₊)
  have hmaps : Set.MapsTo g (V : Set Vec) ((Finset.Icc (-M) M ×ˢ Finset.range (K + 1) :
      Finset (ℤ × ℕ)) : Set (ℤ × ℕ)) := by
    intro v hv
    have hv' : v ∈ V := hv
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_range, Set.mem_Iio, g]
    obtain ⟨q, hq⟩ := hdvd v hv'
    have hqd : det u v / (p : ℤ) = q := by
      rw [hq]; exact Int.mul_ediv_cancel_left q (by exact_mod_cast hp.ne')
    have hqb : |(q : ℝ)| ≤ B / p := by
      have h1 := hdb v hv'
      rw [hq, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hp0] at h1
      rw [le_div_iff₀ hp0]; linarith
    have hqb' := abs_le.mp hqb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hqd]
      have : -q ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · rw [hqd]; exact Int.le_floor.mpr hqb'.2
    · have h1 : ⌊c v / μ⌋₊ ≤ K :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (hc v hv').2 hμ.le)
      omega
  have hinj : Set.InjOn g (V : Set Vec) := by
    intro v hv v' hv' hgv
    have hv1 : v ∈ V := hv
    have hv2 : v' ∈ V := hv'
    simp only [g, Prod.mk.injEq] at hgv
    obtain ⟨hq, hfl⟩ := hgv
    by_contra hne
    have hdet : det u (v - v') = 0 := by
      rw [det_sub_right]
      have e1 := Int.ediv_mul_cancel (hdvd v hv1)
      have e2 := Int.ediv_mul_cancel (hdvd v' hv2)
      rw [← e1, ← e2, hq]; ring
    have hs := hsep v hv1 v' hv2 hne hdet
    have hlt := abs_sub_lt_one_of_floor_eq (div_nonneg (hc v hv1).1 hμ.le)
      (div_nonneg (hc v' hv2).1 hμ.le) hfl
    rw [← sub_div, abs_div, abs_of_pos hμ, div_lt_one hμ] at hlt
    linarith
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_product, Int.card_Icc, Finset.card_range] at hcard
  have hcR : (V.card : ℝ) ≤ ((M + 1 - -M).toNat : ℝ) * ((K : ℝ) + 1) := by
    exact_mod_cast hcard
  have htn : (((M + 1 - -M).toNat : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
    have h : (((M + 1 - -M).toNat : ℕ) : ℤ) = 2 * M + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have h2 : ((((M + 1 - -M).toNat : ℕ) : ℤ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by rw [h]
    push_cast at h2
    exact h2
  rw [htn] at hcR
  have hMle : (M : ℝ) ≤ B / p := Int.floor_le _
  have hKle : (K : ℝ) ≤ L / μ := Nat.floor_le (div_nonneg hL hμ.le)
  have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  calc (V.card : ℝ) ≤ (2 * (M : ℝ) + 1) * ((K : ℝ) + 1) := hcR
    _ ≤ (2 * (B / p) + 1) * (L / μ + 1) := by
        apply mul_le_mul <;> linarith

/-- The core count (COUNT_PROOF.md (1)) in the coordinates `v = (ℓ, h)`. -/
theorem core (Y Ct α : ℝ) (p : ℕ) (V : Finset Vec) (hY : 0 < Y) (hCt : 0 ≤ Ct) (hp : 0 < p)
    (ha : ∀ v ∈ V, |(v.1 : ℝ)| ≤ Ct * Y ∧ (1 : ℝ) / 16 ≤ (v.2 : ℝ) + v.1 * α ∧
      (v.2 : ℝ) + v.1 * α ≤ 16)
    (hb : ∀ v ∈ V, ∀ v' ∈ V, (p : ℤ) ∣ det v v')
    (hc : ∀ x : Vec, x ≠ 0 → Y ^ (-0.8 : ℝ) ≤ max (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * α|) :
    (V.card : ℝ) ≤ 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hY8 : 0 < Y ^ (0.8 : ℝ) := Real.rpow_pos_of_pos hY _
  by_cases hV : V.card ≤ 1
  · have h1 : (V.card : ℝ) ≤ 1 := by exact_mod_cast hV
    have h2 : 0 ≤ 8 * (Ct + 16) ^ 2 * Y / p := by positivity
    have h3 : 0 ≤ 2 * (Ct + 16) * Y ^ (0.8 : ℝ) := by positivity
    linarith
  push Not at hV
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp hV
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Ct + 16 := ⟨_, rfl⟩
  rw [← hR]
  have hR16 : 16 ≤ R := by linarith
  -- the difference set and a difference of least sup norm
  set Dif : Finset Vec :=
    ((V ×ˢ V).filter (fun q => q.1 ≠ q.2)).image (fun q => q.1 - q.2) with hDif
  have memDif : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → v - v' ∈ Dif := by
    intro v hv v' hv' hne
    exact Finset.mem_image.mpr
      ⟨(v, v'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv'⟩, hne⟩, rfl⟩
  have hDne : Dif.Nonempty := ⟨a0 - b0, memDif a0 ha0 b0 hb0 hab0⟩
  obtain ⟨u, huD, humin⟩ := Finset.exists_min_image Dif
    (fun x : Vec => max (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * α|) hDne
  obtain ⟨⟨a, b⟩, hab, hu⟩ := Finset.mem_image.mp huD
  simp only [Finset.mem_filter, Finset.mem_product] at hab
  obtain ⟨⟨ha', hb'⟩, hne⟩ := hab
  simp only at hu hne
  subst hu
  set μ : ℝ := max (|((a - b).1 : ℝ)| / Y) |((a - b).2 : ℝ) + (a - b).1 * α| with hμ
  have hu0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hμlow : Y ^ (-0.8 : ℝ) ≤ μ := hc _ hu0
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.rpow_pos_of_pos hY _) hμlow
  have hmin : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' →
      μ ≤ max (|((v - v').1 : ℝ)| / Y) |((v - v').2 : ℝ) + (v - v').1 * α| :=
    fun v hv v' hv' hvv => humin _ (memDif v hv v' hv' hvv)
  obtain ⟨haa1, haa2, haa3⟩ := ha a ha'
  obtain ⟨hbb1, hbb2, hbb3⟩ := ha b hb'
  have hμup : μ ≤ 2 * R := by
    have e1 : |((a - b).1 : ℝ)| / Y ≤ 2 * R := by
      rw [div_le_iff₀ hY]
      have : ((a - b).1 : ℝ) = (a.1 : ℝ) - b.1 := by simp [Prod.fst_sub]
      rw [this]
      have h1 := abs_le.mp haa1
      have h2 := abs_le.mp hbb1
      have h3 : Ct * Y ≤ R * Y := mul_le_mul_of_nonneg_right (by linarith) hY.le
      rw [abs_le]; constructor <;> linarith
    have e2 : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ 2 * R := by
      have : ((a - b).2 : ℝ) + (a - b).1 * α = ((a.2 : ℝ) + a.1 * α) - ((b.2 : ℝ) + b.1 * α) := by
        simp [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, abs_le]; constructor <;> linarith
    exact max_le e1 e2
  -- every element of V lies on a line `det(u, ·) ∈ pℤ` with `|det(u, ·)| ≤ μ R Y`
  have hdvd : ∀ v ∈ V, (p : ℤ) ∣ det (a - b) v := by
    intro v hv
    rw [det_sub_left]
    exact dvd_sub (hb a ha' v hv) (hb b hb' v hv)
  have hdetbd : ∀ v ∈ V, |((det (a - b) v : ℤ) : ℝ)| ≤ μ * R * Y := by
    intro v hv
    obtain ⟨hv1, hv2, hv3⟩ := ha v hv
    have hu1 : |((a - b).1 : ℝ)| / Y ≤ μ := le_max_left _ _
    have hu2 : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ μ := le_max_right _ _
    have hid : ((det (a - b) v : ℤ) : ℝ) = Y * (((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α) -
        (((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)) := by
      simp only [det, Int.cast_sub, Int.cast_mul]
      field_simp
      ring
    have hb2 : |(v.2 : ℝ) + v.1 * α| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    have hb1 : |(v.1 : ℝ)| / Y ≤ Ct := by rw [div_le_iff₀ hY]; linarith
    have hin : |((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α) -
        (((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)| ≤ μ * R := by
      calc _ ≤ |((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α)| +
            |(((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)| := abs_sub _ _
        _ = (|((a - b).1 : ℝ)| / Y) * |(v.2 : ℝ) + v.1 * α| +
            |((a - b).2 : ℝ) + (a - b).1 * α| * (|(v.1 : ℝ)| / Y) := by
            rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hY]
        _ ≤ μ * 16 + μ * Ct := by
            apply add_le_add
            · exact mul_le_mul hu1 hb2 (abs_nonneg _) hμpos.le
            · exact mul_le_mul hu2 hb1 (by positivity) hμpos.le
        _ = μ * R := by rw [hR]; ring
    rw [hid, abs_mul, abs_of_pos hY]
    calc Y * _ ≤ Y * (μ * R) := mul_le_mul_of_nonneg_left hin hY.le
      _ = μ * R * Y := by ring
  have hB : 0 ≤ μ * R * Y := by positivity
  have hL : (0 : ℝ) ≤ 2 * R := by linarith
  -- the injection, in the coordinate where `T u` attains its sup norm
  have hcount : (V.card : ℝ) ≤ (2 * (μ * R * Y / p) + 1) * (2 * R / μ + 1) := by
    by_cases hcase : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ |((a - b).1 : ℝ)| / Y
    · have hμeq : μ = |((a - b).1 : ℝ)| / Y := max_eq_left hcase
      refine inj_count V (a - b) (fun v => (v.1 : ℝ) / Y + Ct) p hp (μ * R * Y) (2 * R) μ
        hμpos hB hL ?_ hdvd hdetbd ?_
      · intro v hv
        obtain ⟨hv1, -, -⟩ := ha v hv
        have h1 := abs_le.mp hv1
        have h2 : -Ct ≤ (v.1 : ℝ) / Y := by rw [le_div_iff₀ hY]; linarith
        have h3 : (v.1 : ℝ) / Y ≤ Ct := by rw [div_le_iff₀ hY]; linarith
        constructor <;> linarith
      · intro v hv v' hv' hvv hdet
        have hm := hmin v hv v' hv' hvv
        have hp1 := par1 Y α hY (a - b) (v - v') hcase (hμeq ▸ hμpos) hdet
        rw [max_eq_left hp1] at hm
        have : (v.1 : ℝ) / Y + Ct - ((v'.1 : ℝ) / Y + Ct) = ((v - v').1 : ℝ) / Y := by
          simp only [Prod.fst_sub, Int.cast_sub]; ring
        rw [this, abs_div, abs_of_pos hY]
        exact hm
    · push Not at hcase
      have hμeq : μ = |((a - b).2 : ℝ) + (a - b).1 * α| := max_eq_right hcase.le
      refine inj_count V (a - b) (fun v => (v.2 : ℝ) + v.1 * α - 1 / 16) p hp (μ * R * Y) (2 * R) μ
        hμpos hB hL ?_ hdvd hdetbd ?_
      · intro v hv
        obtain ⟨-, hv2, hv3⟩ := ha v hv
        constructor <;> linarith
      · intro v hv v' hv' hvv hdet
        have hm := hmin v hv v' hv' hvv
        have hp2 := par2 Y α hY (a - b) (v - v') hcase.le (hμeq ▸ hμpos) hdet
        rw [max_eq_right hp2] at hm
        have : (v.2 : ℝ) + v.1 * α - 1 / 16 - ((v'.2 : ℝ) + v'.1 * α - 1 / 16) =
            ((v - v').2 : ℝ) + (v - v').1 * α := by
          simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
        rw [this]
        exact hm
  -- final arithmetic: (2μRY/p + 1)(2R/μ + 1) ≤ 8R²Y/p + 2RY^{0.8} + 1
  have e1 : (2 * (μ * R * Y / p) + 1) * (2 * R / μ + 1) =
      4 * R ^ 2 * Y / p + 2 * (μ * R * Y / p) + 2 * R / μ + 1 := by
    field_simp
    ring
  have e2 : 2 * (μ * R * Y / p) ≤ 4 * R ^ 2 * Y / p := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hp0]
    have : 0 ≤ R * Y := by positivity
    nlinarith
  have e3 : 2 * R / μ ≤ 2 * R * Y ^ (0.8 : ℝ) := by
    have hinv : μ⁻¹ ≤ Y ^ (0.8 : ℝ) := by
      have h := hμlow
      rw [Real.rpow_neg hY.le] at h
      exact inv_le_of_inv_le₀ hY8 h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by linarith)
  have e4 : 4 * R ^ 2 * Y / p + 4 * R ^ 2 * Y / p = 8 * R ^ 2 * Y / p := by ring
  linarith

end CountLineProof


/-!
Proof of the frozen `B2Pieces.CountLine` (n42), the paper line 810's count,
following COUNT_PROOF.md. A counted `z` is sent to `(ℓ, h) = (det(z_*, z)/D, det(z, w))`, where `w` is
the chosen companion (`det(z_*, w) = 1`). Then `z = h z_* + ℓ D w` (so the map is injective),
`τ(z)/τ(z_*) = h + ℓ D r_z` (so the image lies in `K`), `det(z, z') = -D det((ℓ,h), (ℓ',h'))` (so equal
lines mod `p` and `p ∤ D` make the pairwise determinants divisible by `p`), and the fixed-`D` clause of
the first test gives `‖T x‖_∞ ≥ Y^{-0.8}` for every nonzero integer pair. `CountLineProof.core` counts.
-/

namespace CountLineProof

open Reg Count Dirty

/-- Two vectors on the same line of `P^1(F_p)` (in the `lineP` chart) have determinant divisible by `p`. -/
theorem dvd_det_of_lineP_eq (p : ℕ) (hp : p.Prime) (z z' : Vec) (h : lineP p z = lineP p z') :
    (p : ℤ) ∣ det z z' := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold lineP at h
  simp only [det, Int.cast_sub, Int.cast_mul]
  by_cases h1 : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases h2 : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [h1, h2]; ring
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
    have h' := h
    field_simp at h'
    linear_combination h'

/-- Cramer's rule for a determinant-one pair `(z_*, w)`: `z = det(z,w) z_* + det(z_*,z) w`. -/
theorem cramer (zs w z : Vec) (h : det zs w = 1) :
    z = (det z w * zs.1 + det zs z * w.1, det z w * zs.2 + det zs z * w.2) := by
  simp only [det] at h
  ext
  · simp only [det]; linear_combination (-z.1) * h
  · simp only [det]; linear_combination (-z.2) * h

/-- The count, for any finite set `S` whose elements satisfy the counted conditions. -/
theorem count_le (X : Data) (zs : X.Zz.Pos) (Dd p : ℕ) (Y Ct : ℝ) (lam : Option (ZMod p))
    (S : Finset Vec) (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (hp : p.Prime) (hpD : ¬ p ∣ Dd)
    (hT : ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Y ^ (0.2 : ℝ) →
      Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs))
    (hS : ∀ z ∈ S, z ∈ X.Zz.points ∧ (Dd : ℤ) ∣ det zs.1 z ∧
      |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * Y ∧ lineP p z = lam) :
    (S.card : ℝ) ≤ 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 := by
  have hY0 : 0 < Y := by linarith
  set w : Vec := w_z X.W zs with hw
  have hdet1 : det zs.1 w = 1 := X.W.det_one zs
  have hdet1R : ((zs.1.1 : ℤ) : ℝ) * (w.2 : ℝ) - (zs.1.2 : ℝ) * (w.1 : ℝ) = 1 := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) hdet1
    simp only [det, Int.cast_sub, Int.cast_mul, Int.cast_one] at h
    exact h
  set r : ℝ := r_z X.W zs with hr
  have hr' : r = tau X.ρ w / tau X.ρ zs.1 := rfl
  have htau0 : (1 : ℝ) / 16 ≤ tau X.ρ zs.1 := by
    have h := (X.Zz.ratio_bounds e1 X.Zz.root_mem zs.1 zs.2).1
    have he : tau X.ρ e1 = 1 := by simp [tau, e1]
    rwa [he, div_one] at h
  have htaupos : 0 < tau X.ρ zs.1 := by linarith
  -- injectivity of `z ↦ (det(z_*,z)/D, det(z,w))` on `S`
  have hinj : Set.InjOn (fun z : Vec => (det zs.1 z / (Dd : ℤ), det z w)) (S : Set Vec) := by
    intro z hz z' hz' h
    have hz1 : z ∈ S := hz
    have hz2 : z' ∈ S := hz'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : det zs.1 z = det zs.1 z' := by
      rw [← Int.ediv_mul_cancel (hS z hz1).2.1, ← Int.ediv_mul_cancel (hS z' hz2).2.1, h1]
    rw [cramer zs.1 w z hdet1, cramer zs.1 w z' hdet1, h2, h3]
  rw [← Finset.card_image_of_injOn hinj]
  apply CountLineProof.core Y Ct ((Dd : ℝ) * r) p _ hY0 hCt hp.pos
  · -- the image lies in `K`
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hzP, hzD, hzC, -⟩ := hS z hz
    refine ⟨hzC, ?_⟩
    have hm : ((det zs.1 z / Dd : ℤ) : ℝ) * (Dd : ℝ) = ((det zs.1 z : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hzD
    have htz : tau X.ρ z = ((det z w : ℤ) : ℝ) * tau X.ρ zs.1 +
        ((det zs.1 z : ℤ) : ℝ) * tau X.ρ w := by
      simp only [tau, det, Int.cast_sub, Int.cast_mul]
      linear_combination (-(z.1 : ℝ) + X.ρ * (z.2 : ℝ)) * hdet1R
    have hkey : ((det z w : ℤ) : ℝ) + ((det zs.1 z / Dd : ℤ) : ℝ) * ((Dd : ℝ) * r) =
        tau X.ρ z / tau X.ρ zs.1 := by
      rw [hr', htz, ← hm]
      field_simp
    have hrat := X.Zz.ratio_bounds zs.1 zs.2 z hzP
    simp only
    rw [hkey]
    exact hrat
  · -- pairwise determinants are divisible by `p`
    intro v hv v' hv'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨-, hzD, -, hzL⟩ := hS z hz
    obtain ⟨-, hz'D, -, hz'L⟩ := hS z' hz'
    have hpz : (p : ℤ) ∣ det z z' := dvd_det_of_lineP_eq p hp z z' (hzL.trans hz'L.symm)
    have hpl : det z z' = det zs.1 z' * det z w - det zs.1 z * det z' w := by
      have h := hdet1
      simp only [det] at h ⊢
      linear_combination (-(z.1 * z'.2 - z.2 * z'.1)) * h
    have hm := Int.ediv_mul_cancel hzD
    have hm' := Int.ediv_mul_cancel hz'D
    have hfac : (Dd : ℤ) * det (det zs.1 z / (Dd : ℤ), det z w) (det zs.1 z' / (Dd : ℤ), det z' w) =
        -(det z z') := by
      rw [hpl]
      simp only [det] at hm hm' ⊢
      linear_combination (z'.1 * w.2 - z'.2 * w.1) * hm - (z.1 * w.2 - z.2 * w.1) * hm'
    have hdiv : (p : ℤ) ∣ (Dd : ℤ) *
        det (det zs.1 z / (Dd : ℤ), det z w) (det zs.1 z' / (Dd : ℤ), det z' w) := by
      rw [hfac]; exact (dvd_neg).mpr hpz
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpi.dvd_or_dvd hdiv with h | h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hpD
    · exact h
  · -- the first test bounds the sup norm of every nonzero lattice vector from below
    intro x hx
    have hY87 : Y ^ (-0.8 : ℝ) ≤ Y ^ (-0.7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    have hY8one : Y ^ (-0.8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := by
        intro h2; apply hx; exact Prod.ext hx1 h2
      have h1 : (1 : ℝ) ≤ |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
        rw [hx1, Int.cast_zero, zero_mul, add_zero, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hx2
      exact le_trans hY8one (le_trans h1 (le_max_right _ _))
    · have hn1 : 1 ≤ x.1.natAbs := Int.natAbs_pos.mpr hx1
      have hnR : ((x.1.natAbs : ℕ) : ℝ) = |(x.1 : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      by_cases hsmall : ((x.1.natAbs : ℕ) : ℝ) ≤ Y ^ (0.2 : ℝ)
      · have h1 := hT x.1.natAbs hn1 hsmall
        have h2 : dZ ((x.1.natAbs : ℝ) * Dd * r) ≤ |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
          unfold dZ
          rcases Int.natAbs_eq x.1 with h | h
          · have hc : (x.1 : ℝ) = ((x.1.natAbs : ℕ) : ℝ) := by
              rw [← Int.cast_natCast]; exact congrArg (fun t : ℤ => (t : ℝ)) h
            have := round_le ((x.1.natAbs : ℝ) * Dd * r) (-x.2)
            calc _ ≤ |(x.1.natAbs : ℝ) * Dd * r - ((-x.2 : ℤ) : ℝ)| := this
              _ = |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
                  rw [hc]; congr 1; push_cast; ring
          · have hc : (x.1 : ℝ) = -((x.1.natAbs : ℕ) : ℝ) := by
              rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (fun t : ℤ => (t : ℝ)) h
            have := round_le ((x.1.natAbs : ℝ) * Dd * r) x.2
            calc _ ≤ |(x.1.natAbs : ℝ) * Dd * r - ((x.2 : ℤ) : ℝ)| := this
              _ = |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
                  rw [hc, ← abs_neg]; congr 1; ring
        have h3 := le_max_right (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)|
        linarith
      · push Not at hsmall
        have e : Y ^ (-0.8 : ℝ) = Y ^ (0.2 : ℝ) / Y := by
          rw [show (-0.8 : ℝ) = 0.2 - 1 by norm_num, Real.rpow_sub hY0, Real.rpow_one]
        have h1 : Y ^ (-0.8 : ℝ) < |(x.1 : ℝ)| / Y := by
          rw [← hnR, e]; exact div_lt_div_of_pos_right hsmall hY0
        exact le_trans h1.le (le_max_left _ _)

/-- `B2Pieces.CountLine` (n42), as frozen in `B2Pieces.lean` (sha256 e012bd80...). -/
theorem main : B2Pieces.CountLine := by
  intro X zs Dd p Y Ct lam _hD hY hCt hp hpD hT
  exact count_le X zs Dd p Y Ct lam _ hY hCt hp hpD hT (fun z hz => Finset.mem_filter.mp hz)

end CountLineProof
end


-- 原模块 Weight314Base
section
namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical

abbrev Arrivals (D : Setup) := (i : Fin D.K) → {p : D.S // D.band p = i}
abbrev Omissions (D : Setup) (t : State D) :=
  (i : Fin D.K) → {p : D.S // p ∈ grp t ∧ D.band p = i}

theorem omission_card (D : Setup) (t : State D) :
    Fintype.card (Omissions D t) = (D.J + 1) ^ D.K := by
  rw [Fintype.card_pi]
  have hi (i : Fin D.K) : Fintype.card {p : D.S // p ∈ grp t ∧ D.band p = i} = D.J + 1 := by
    let e : {p : D.S // p ∈ grp t ∧ D.band p = i} ≃
        {p : D.S // p ∈ (grp t).filter (fun p => D.band p = i)} :=
      Equiv.subtypeEquivRight (fun p => by simp only [Finset.mem_filter])
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact t.property i
  simp_rw [hi]
  simp

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem nu_nonneg (X : Data) (p : Site X) : 0 ≤ nu (setup X) p := by
  exact inv_nonneg.mpr (mul_nonneg (V_nonneg X _) (Nat.cast_nonneg _))

theorem site_card (X : Data) (p : Site X) : n (setup X) p = p.2.1 + 1 := by
  letI : NeZero p.2.1 := ⟨(Finset.mem_filter.mp p.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod p.2.1)) = _
  simp only [Fintype.card_option, ZMod.card]

theorem mass_one_band (X : Data) (i : Fin X.K) :
    ∑ p : {p : Site X // p.1 = i}, nu (setup X) p.1 ≤ 1 := by
  let e : {p : Site X // p.1 = i} ≃ (P X i) :=
    { toFun := fun p => by rcases p with ⟨⟨j,p⟩, h⟩; dsimp at h; subst j; exact p
      invFun := fun p => ⟨⟨i,p⟩, rfl⟩
      left_inv := by rintro ⟨⟨j,p⟩,h⟩; dsimp at h; subst j; rfl
      right_inv := by intro p; rfl }
  have he := e.sum_comp (fun p : P X i => (Vb X i * ((p.1 : ℝ) + 1))⁻¹)
  have hn (p : {p : Site X // p.1 = i}) :
      nu (setup X) p.1 = (Vb X i * (((e p).1 : ℝ) + 1))⁻¹ := by
    rcases p with ⟨⟨j,p⟩,h⟩
    dsimp at h
    subst j
    change (Vb X i * (n (setup X) ⟨i,p⟩ : ℝ))⁻¹ = _
    rw [site_card]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  simp_rw [hn]
  rw [he]
  rw [← Finset.sum_subtype (P X i) (by simp) (fun p : ℕ => (Vb X i * ((p : ℝ) + 1))⁻¹)]
  have hv := V_nonneg X i
  calc ∑ p ∈ P X i, (Vb X i * ((p : ℝ) + 1))⁻¹
      ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p + 1) hp0).mpr (by linarith)
    _ = (Vb X i)⁻¹ * Vb X i := by rw [← Finset.mul_sum]; rfl
    _ ≤ 1 := by by_cases hh : Vb X i = 0 <;> simp [hh]

end
end B2Weight314
end


-- 原模块 Weight314Factor
section
namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 800000

/-- One arrival's factor, with the excited-set condition kept local to its band. -/
def localWeight (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (i : Fin D.K) (p : {p : D.S // D.band p = i}) : ℝ :=
  if i ∈ I then (if p.1 ∈ E then (D.V i)⁻¹ else 0) else nu D p.1

theorem point_product (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (b : Arrivals D) :
    (∏ i, localWeight D I E i (b i)) =
      if ∀ i ∈ I, (b i).1 ∈ E then
        (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (b i).1
      else 0 := by
  by_cases hb : ∀ i ∈ I, (b i).1 ∈ E
  · rw [ite_eq_left hb]
    calc
      (∏ i, localWeight D I E i (b i)) =
          ∏ i, if i ∈ I then (D.V i)⁻¹ else nu D (b i).1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ I
        · simp [localWeight, hi, hb i hi]
        · simp [localWeight, hi]
      _ = _ := by rw [Finset.prod_ite]; simp
  · rw [ite_eq_right hb]
    push Not at hb
    obtain ⟨i, hi, hbi⟩ := hb
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localWeight, hi, hbi])

/-- Exact cancellation of the omission average and finite distributivity over arrivals. -/
theorem sum_factorization (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (t : State D) :
    (∑ c : Omissions D t × Arrivals D,
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (c.2 i).1
      else 0) = ∏ i, ∑ p, localWeight D I E i p := by
  let avg : ℝ := (((D.J : ℝ) + 1) ^ D.K)⁻¹
  have havg : (Fintype.card (Omissions D t) : ℝ) * avg = 1 := by
    rw [omission_card]
    change (((D.J + 1) ^ D.K : ℕ) : ℝ) * (((D.J : ℝ) + 1) ^ D.K)⁻¹ = 1
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by positivity))
  calc
    _ = ∑ a : Omissions D t, ∑ b : Arrivals D,
        avg * (∏ i, localWeight D I E i (b i)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [point_product]
      dsimp only [avg]
      split_ifs <;> ring
    _ = (Fintype.card (Omissions D t) : ℝ) *
        (avg * ∑ b : Arrivals D, ∏ i, localWeight D I E i (b i)) := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ = ∑ b : Arrivals D, ∏ i, localWeight D I E i (b i) := by
      rw [← mul_assoc, havg, one_mul]
    _ = _ := (Fintype.prod_sum (fun i p => localWeight D I E i p)).symm

end
end B2Weight314
end


-- 原模块 Weight314Bound
section
namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 1200000

/-- Summing a constant over the sites of E in one band uses at most E.card terms. -/
theorem masked_sum_le (D : Setup) (i : Fin D.K) (E : Finset D.S) (a : ℝ)
    (ha : 0 ≤ a) :
    (∑ p : {p : D.S // D.band p = i}, if p.1 ∈ E then a else 0) ≤
      (E.card : ℝ) * a := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : D.S => D.band p = i))
    (by simp) (fun p : D.S => if p ∈ E then a else 0)]
  calc
    (∑ p ∈ Finset.univ.filter (fun p : D.S => D.band p = i), if p ∈ E then a else 0) =
        ∑ p ∈ (Finset.univ.filter (fun p : D.S => D.band p = i)).filter (fun p => p ∈ E), a := by
      conv_rhs => rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ E, a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p _ _
        exact ha
    _ = _ := by simp [nsmul_eq_mul]

theorem localWeight_nonneg (D : Setup) (I : Finset (Fin D.K))
    (E : Finset D.S) (hV : ∀ i, 0 ≤ D.V i) (hnu : ∀ p, 0 ≤ nu D p)
    (i : Fin D.K) (p : {p : D.S // D.band p = i}) :
    0 ≤ localWeight D I E i p := by
  by_cases hi : i ∈ I
  · by_cases hp : p.1 ∈ E
    · simpa only [localWeight, ite_eq_left hi, ite_eq_left hp] using inv_nonneg.mpr (hV i)
    · simp only [localWeight, ite_eq_left hi, ite_eq_right hp, le_refl]
  · simpa only [localWeight, ite_eq_right hi] using hnu p.1

theorem local_sum_le (D : Setup) (v0 : ℝ) (B : ℕ) (I : Finset (Fin D.K))
    (E : Finset D.S) (hv0 : 0 < v0) (hv : ∀ i, v0 ≤ D.V i)
    (hE : E.card ≤ B) (hB : (1 : ℝ) ≤ B)
    (hmass : ∀ i, (∑ p : {p : D.S // D.band p = i}, nu D p.1) ≤ 1)
    (i : Fin D.K) :
    (∑ p, localWeight D I E i p) ≤ (B : ℝ) * max 1 v0⁻¹ := by
  by_cases hi : i ∈ I
  · simp only [localWeight, ite_eq_left hi]
    calc
      _ ≤ (E.card : ℝ) * (D.V i)⁻¹ :=
        masked_sum_le D i E _ (inv_nonneg.mpr (le_trans hv0.le (hv i)))
      _ ≤ (B : ℝ) * v0⁻¹ := by
        apply mul_le_mul (by exact_mod_cast hE)
        · exact (inv_le_inv₀ (lt_of_lt_of_le hv0 (hv i)) hv0).mpr (hv i)
        · exact inv_nonneg.mpr (le_trans hv0.le (hv i))
        · exact Nat.cast_nonneg B
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg B)
  · simp only [localWeight, ite_eq_right hi]
    calc
      _ ≤ 1 := hmass i
      _ ≤ _ := by
        simpa only [one_mul] using
          (mul_le_mul hB (le_max_left (1 : ℝ) v0⁻¹) zero_le_one (Nat.cast_nonneg B))

theorem weight_bound (D : Setup) (v0 : ℝ) (B : ℕ) (I : Finset (Fin D.K))
    (E : Finset D.S) (t : State D)
    (hv0 : 0 < v0) (hv : ∀ i, v0 ≤ D.V i) (hE : E.card ≤ B) (hI : I.Nonempty)
    (hnu : ∀ p, 0 ≤ nu D p)
    (hmass : ∀ i, (∑ p : {p : D.S // D.band p = i}, nu D p.1) ≤ 1) :
    (∑ c : Omissions D t × Arrivals D,
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (c.2 i).1
      else 0) ≤ (B : ℝ) ^ D.K * (max 1 v0⁻¹) ^ D.K := by
  rw [sum_factorization]
  by_cases hB : B = 0
  · have hEmpty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨i, hi⟩ := hI
    have hzero : (∑ p, localWeight D I E i p) = 0 := by
      simp [localWeight, hi, hEmpty]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    positivity
  · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hB)
    calc
      _ ≤ ∏ _i : Fin D.K, (B : ℝ) * max 1 v0⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg
            (fun p _ => localWeight_nonneg D I E (fun j => le_trans hv0.le (hv j)) hnu i p)
        · intro i _
          exact local_sum_le D v0 B I E hv0 hv hE hB1 hmass i
      _ = _ := by simp [mul_pow]

end
end B2Weight314
end


-- 原模块 Weight314Main
section
namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 800000

/-- A sum is independent of the chosen Fintype enumeration. The instances are explicit data. -/
theorem sum_instances {α : Type} (F G : Fintype α) (f g : α → ℝ)
    (h : ∀ a, f a = g a) :
    @Finset.sum α ℝ _ (@Finset.univ α F) f =
      @Finset.sum α ℝ _ (@Finset.univ α G) g := by
  cases Subsingleton.elim F G
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem main : B2Pieces.WeightBound := by
  intro X v0 B I E t hv0 hv hE hI
  have hmass (i : Fin (setup X).K) :
      (∑ p : {p : (setup X).S // (setup X).band p = i}, nu (setup X) p.1) ≤ 1 := by
    convert mass_one_band X i using 1
    refine sum_instances _ _ _ _ ?_
    intro p
    rfl
  have hbound := weight_bound (setup X) v0 B I E t hv0 hv hE hI
    (nu_nonneg X) hmass
  convert hbound using 1
  · refine sum_instances _ _ _ _ ?_
    intro c
    rfl
  · rfl

end
end B2Weight314
end


-- 原模块 B2ColReducePf
section
/-!
# Proof of the frozen `B2Pieces.ColReduce` (Box node n44, piece (c) of B2Col n23)

Adapted from Dirty's `CompCol274.col_estimate` (the proof of `Dirty.CompF0`, there for `I = ∅`).
The imported `DirtyT2`, `T2LiftLem`, `T2SumFPf`, `T2DetSPf` and `CompChoices274` are Dirty's files,
byte-identical, passed as proof files of this check; from them this file uses `P263.summandsF_holds`
(the weighted entry of (eq:summands)), `P263.detS_holds` (line 784, "these data determine s"),
`P263.lift_of_ne` (a nonzero entry satisfies (eq:lift)) and the key enumeration of `CompChoices274`.

Fix the column `t = (z', G', E', λ')`. A row with a nonzero entry is joined to `t`; its key is the omission
tuple `a` (sites of `G' \ G`) and the arrival tuple `b` (sites of `G \ G'`). For an active row:
* its weighted entry is `‖Ψ^comp‖ (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i) ≤ H · w(key)`, and `b_i ∈ E'` for
 `i ∈ I` (lift condition), so the indicator of the key weight is `1`;
* the rows with one key `c` map injectively (DetS) to positions `z` counted by the hypothesis at `z_* = z'`,
 `D = Dprod` (fixed by the key, an omission product of `G'` with `d0 ≤ D < 2 d0` from `env ≠ 0`, so the
 column's Test1 gives the fixed-`D` clause), `p = b_{i*}` for some `i* ∈ I` (prime, `p ∤ D` by disjointness
 of the bands, `f ≤ p` from `e^{w_i} < p`), and `λ = [z]_p` read off `λ'_{b_{i*}}`;
* hence each key contributes at most `N0 · H · w(key)`, and `0 ≤ N0` covers the keys with no active row.
-/

set_option maxHeartbeats 1000000

namespace B2Pieces.ColReducePf

open Reg Count Dirty Dirty.CompChoices274
noncomputable section
open Classical

abbrev state {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

/-- Two sites with the same prime are equal: the bands are disjoint (`BandHyp`). -/
theorem site_eq {X : Data} (hB : BandHyp X) {a b : Site X} (h : val a = val b) : a = b := by
  obtain ⟨i, pa, ha⟩ := a
  obtain ⟨j, pb, hb⟩ := b
  change pa = pb at h
  subst h
  by_cases hij : i = j
  · subst hij
    rfl
  · exact absurd (hB.2 i j hij) (fun hd => Finset.disjoint_left.mp hd
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)

theorem site_prime {X : Data} (a : Site X) : (val a).Prime := (Finset.mem_filter.mp a.2.2).2

theorem site_band {X : Data} (a : Site X) : val a ∈ X.band a.1 := (Finset.mem_filter.mp a.2.2).1

/-- A nonzero `Ψ^comp` forces `D ∣ det(z,z')` and `d0 ≤ D < 2 d0`. -/
theorem psiComp_facts {k : Kern} {z z' : Vec} {Dd a b : ℕ} (h : PsiComp k z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 := by
  have he : env k z z' Dd a b ≠ 0 := by
    intro h0
    apply h
    simp only [PsiComp, h0, Complex.ofReal_zero, zero_mul]
  unfold env at he
  split_ifs at he with hd hc
  · exact ⟨hd, hc.1, hc.2⟩
  · simp at he
  · exact absurd rfl he

/-- Products over the sites of a transversal with band outside `I`, re-indexed by the bands. -/
theorem prod_filter_enum {D : Setup} (I : Finset (Fin D.K)) (U : Finset D.S) (h : transversal D U)
    (w : D.S → ℝ) :
    ∏ p ∈ U.filter (fun p => D.band p ∉ I), w p =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), w (enumerate D U h i).1 := by
  rw [Finset.prod_filter, Finset.prod_filter, enumeration_product D U h]
  apply Finset.prod_congr rfl
  intro i _
  simp only [(enumerate D U h i).property]

/-- `G \ image o = H ∩ G` when `image o = G \ H` (the omitted sites are `G \ H`). -/
theorem omission_prod {X : Data} (G H : Finset (Site X)) (o : Fin X.K → Site X)
    (himg : Finset.univ.image o = G \ H) :
    G \ Finset.univ.image o = H ∩ G := by
  rw [himg]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

variable (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)

abbrev Active := {q : QuadB (setup X) B //
  MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 ≠ 0}

theorem support (q : Active X k good St I B t) :
    Joined (setup X) (state q.1) (state t) ∧ good (state q.1) ∧ good (state t) ∧
      kComp X k (state q.1) (state t) ≠ 0 := by
  have hh : AAAof (setup X) good (kComp X k) (state q.1) (state t) ≠ 0 := by
    intro hz
    exact q.property (by simp only [MSI, hz, zero_mul])
  unfold AAAof at hh
  split_ifs at hh with hc
  · exact ⟨hc.1, hc.2.1, hc.2.2, fun hz => hh (by rw [hz, mul_zero])⟩
  · exact (hh rfl).elim

def key (q : Active X k good St I B t) :
    Omissions (setup X) (state t) × Arrivals (setup X) :=
  ⟨omission (setup X) (state q.1) (state t) (support X k good St I B t q).1,
   enumerate (setup X) (grp (state q.1) \ grp (state t))
     (joined_difference (setup X) _ _ (support X k good St I B t q).1)⟩

theorem differences (q r : Active X k good St I B t)
    (h : key X k good St I B t q = key X k good St I B t r) :
    grp (state t) \ grp (state q.1) = grp (state t) \ grp (state r.1) ∧
    grp (state q.1) \ grp (state t) = grp (state r.1) \ grp (state t) := by
  constructor
  · rw [← omission_range (setup X) (state q.1) (state t) (support X k good St I B t q).1,
      ← omission_range (setup X) (state r.1) (state t) (support X k good St I B t r).1]
    exact congrArg (fun a : Omissions (setup X) (state t) => Finset.univ.image (fun i => (a i).1))
      (congrArg Prod.fst h)
  · rw [← enumeration_range (setup X) _
        (joined_difference (setup X) _ _ (support X k good St I B t q).1),
      ← enumeration_range (setup X) _
        (joined_difference (setup X) _ _ (support X k good St I B t r).1)]
    exact congrArg (fun b : Arrivals (setup X) => Finset.univ.image (fun i => (b i).1))
      (congrArg Prod.snd h)

theorem fixed_D (q r : Active X k good St I B t)
    (h : key X k good St I B t q = key X k good St I B t r) :
    Dprod X (state q.1) (state t) = Dprod X (state r.1) (state t) := by
  have hd := (differences X k good St I B t q r h).1
  have hi : grp (state q.1) ∩ grp (state t) = grp (state r.1) ∩ grp (state t) := by
    ext p
    have hh := Finset.ext_iff.mp hd p
    simp only [Finset.mem_sdiff, Finset.mem_inter] at *
    tauto
  unfold Dprod
  rw [hi]

/-- The arriving site `b_i` of an active row lies in `G \ G'`. -/
theorem arrival_mem (q : Active X k good St I B t) (i : Fin X.K) :
    ((key X k good St I B t q).2 i).1 ∈ grp (state q.1) \ grp (state t) :=
  ((bandEquiv (setup X) _ (joined_difference (setup X) _ _ (support X k good St I B t q).1)).symm
    i).property

/-- For `i ∈ I` the arriving site `b_i` is excited in the column, with label `[z]_{b_i}` (eq:lift). -/
theorem arrival_label (q : Active X k good St I B t) (i : Fin X.K) (hi : i ∈ I) :
    t.1.1.2 ((key X k good St I B t q).2 i).1 =
      some ((setup X).line (pos (state q.1)) ((key X k good St I B t q).2 i).1) := by
  have hl := (P263.lift_of_ne q.2).2.1 _ (arrival_mem X k good St I B t q i)
  have hb : (setup X).band ((key X k good St I B t q).2 i).1 ∈ I := by
    rw [((key X k good St I B t q).2 i).2]
    exact hi
  split_ifs at hl with hb'
  · exact hl
  · exact absurd hb hb'

theorem key_exc (q : Active X k good St I B t) :
    ∀ i ∈ I, ((key X k good St I B t q).2 i).1 ∈ exc t.1 := by
  intro i hi
  simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [arrival_label X k good St I B t q i hi]
  rfl

/-- The rows with one key number at most `N0`. -/
theorem active_count (f T N0 : ℝ) (hB : BandHyp X) (hf : ∀ i, Real.log f ≤ X.w i)
    (hgood : ∀ s, good s → Test1 X k s) (hN0 : 0 ≤ N0)
    (hs : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ T)
    (hcount : ∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤ N0)
    (hI : I.Nonempty)
    (c : Omissions (setup X) (state t) × Arrivals (setup X)) :
    (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) ≤ N0 := by
  let F := {q : Active X k good St I B t // key X k good St I B t q = c}
  by_cases hne : Nonempty F
  · obtain ⟨r⟩ := hne
    obtain ⟨istar, hist⟩ := hI
    let ps : Site X := (c.2 istar).1
    let p : ℕ := val ps
    let d : ℕ := Dprod X (state r.1.1) (state t)
    let lam : Option (ZMod p) := lineP p (pos (state r.1.1)).1
    let S := X.Zz.points.filter (fun z => (d : ℤ) ∣ det (pos (state t)).1 z ∧
      |((det (pos (state t)).1 z / d : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)
    have hps (q : F) : ((key X k good St I B t q.1).2 istar).1 = ps := by
      rw [q.2]
    have hpsmem (q : F) : ps ∈ grp (state q.1.1) \ grp (state t) := by
      rw [← hps q]
      exact arrival_mem X k good St I B t q.1 istar
    have hline (q : F) : lineP p (pos (state q.1.1)).1 = lam := by
      have h1 := arrival_label X k good St I B t q.1 istar hist
      have h2 := arrival_label X k good St I B t r.1 istar hist
      rw [hps q] at h1
      rw [hps r] at h2
      exact Option.some.inj (h1.symm.trans h2)
    have hD (q : F) : Dprod X (state q.1.1) (state t) = d :=
      fixed_D X k good St I B t q.1 r.1 (q.2.trans r.2.symm)
    have hpsi (q : F) : PsiComp k (pos (state q.1.1)).1 (pos (state t)).1 d
        (aprod X (state q.1.1) (state t)) (bprod X (state q.1.1) (state t)) ≠ 0 := by
      have hn : PsiComp k (pos (state q.1.1)).1 (pos (state t)).1 (Dprod X (state q.1.1) (state t))
          (aprod X (state q.1.1) (state t)) (bprod X (state q.1.1) (state t)) ≠ 0 :=
        (support X k good St I B t q.1).2.2.2
      rwa [hD q] at hn
    have hm (q : F) : (pos (state q.1.1)).1 ∈ S := by
      obtain ⟨hd, -, -⟩ := psiComp_facts (hpsi q)
      have hb := hs _ _ _ _ _ (hpsi q)
      have hrev : det (pos (state t)).1 (pos (state q.1.1)).1 =
          -det (pos (state q.1.1)).1 (pos (state t)).1 := by unfold det; ring
      refine Finset.mem_filter.mpr ⟨(pos (state q.1.1)).2, ?_, ?_, hline q⟩
      · rw [hrev]
        exact dvd_neg.mpr hd
      · rw [hrev, Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg]
        exact hb
    let g : F → S := fun q => ⟨(pos (state q.1.1)).1, hm q⟩
    have hg : Function.Injective g := by
      intro q q' hqq
      have hvv : (pos (state q.1.1)).1 = (pos (state q'.1.1)).1 :=
        congrArg (fun x : S => x.1) hqq
      have hv : pos (state q.1.1) = pos (state q'.1.1) := Subtype.ext hvv
      have hd := differences X k good St I B t q.1 q'.1 (q.2.trans q'.2.symm)
      have he := P263.detS_holds (setup X) (AAAof (setup X) good (kComp X k)) St I
        q.1.1.1 q'.1.1.1 t.1 q.1.2 q'.1.2 hv hd.1 hd.2
      exact Subtype.ext (Subtype.ext (Subtype.ext he))
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe] at hc
    have hcR : (Fintype.card F : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
    refine hcR.trans (hcount (pos (state t)) d p lam ?_ ?_ ?_ ?_ ?_)
    · -- `1 ≤ D`: a product of primes
      have h0 : 0 < ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q :=
        Finset.prod_pos (fun q _ => (site_prime (X := X) q).pos)
      change 1 ≤ ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q
      omega
    · exact site_prime ps
    · -- `p ∤ D`: `p = b_{i*}` is a site outside `G'`, and sites are determined by their primes
      intro hdvd
      have hdvd' : p ∣ ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q := hdvd
      obtain ⟨a, ha, hpa⟩ := ((site_prime ps).prime.dvd_finsetProd_iff _).mp hdvd'
      have hpa' : val ps = val (X := X) a :=
        (Nat.prime_dvd_prime_iff_eq (site_prime ps) (site_prime (X := X) a)).mp hpa
      have hsa : ps = a := site_eq hB hpa'
      have hat : a ∈ grp (state t) := (Finset.mem_inter.mp ha).2
      apply (Finset.mem_sdiff.mp (hpsmem r)).2
      rw [hsa]
      exact hat
    · -- `f ≤ p`: `e^{w_i} < p` and `log f ≤ w_i`
      have h1 := (hB.1 ps.1 p (site_band ps)).2
      by_cases hf0 : f ≤ 0
      · exact hf0.trans (Nat.cast_nonneg _)
      · have hf0' : 0 < f := not_le.mp hf0
        have h2 : f ≤ Real.exp (X.w ps.1) := by
          calc f = Real.exp (Real.log f) := (Real.exp_log hf0').symm
            _ ≤ Real.exp (X.w ps.1) := Real.exp_le_exp.mpr (hf ps.1)
        linarith
    · -- the fixed-`D` clause: Test1 of the column at the omission product `D`
      have ht1 : Test1 X k (state t) := hgood (state t) (support X k good St I B t r.1).2.2.1
      obtain ⟨-, hd0, hd1⟩ := psiComp_facts (hpsi r)
      have hom : IsOmission X (grp (state t)) d := by
        have hc1 : (key X k good St I B t r.1).1 = c.1 := congrArg Prod.fst r.2
        have himg : Finset.univ.image (fun i => ((c.1 i).1 : Site X)) =
            grp (state t) \ grp (state r.1.1) := by
          rw [← hc1]
          exact omission_range (setup X) (state r.1.1) (state t) (support X k good St I B t r.1).1
        refine ⟨fun i => (c.1 i).1, fun i => (c.1 i).2, ?_⟩
        rw [omission_prod (grp (state t)) (grp (state r.1.1)) (fun i => (c.1 i).1) himg]
        rfl
      exact ht1 d hom hd0 hd1
  · have : IsEmpty F := not_nonempty_iff.mp hne
    change (Fintype.card F : ℝ) ≤ _
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    exact hN0

/-- The key weight of `WeightBound` at the column, with `E = exc t`. -/
def wt (c : Omissions (setup X) (state t) × Arrivals (setup X)) : ℝ :=
  if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
    (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
  else 0

/-- The weighted entry `|M(s,t)| g(s)/g(t)` of the comparison matrix. -/
def term (q : QuadB (setup X) B) : ℝ :=
  ‖MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1‖ *
    (gw (setup X) q.1 / gw (setup X) t.1)

theorem wt_nonneg (c : Omissions (setup X) (state t) × Arrivals (setup X)) : 0 ≤ wt X I B t c := by
  unfold wt
  split_ifs
  · apply mul_nonneg (mul_nonneg (by positivity) _)
    · exact Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
    · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (V_positive_or_zero X i))
  · exact le_refl 0

/-- An active weighted entry is at most `H` times the weight of its key. -/
theorem term_le (H : ℝ) (hn : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H)
    (q : Active X k good St I B t) :
    term X k good St I B t q.1 ≤ H * wt X I B t (key X k good St I B t q) := by
  have hsupp := support X k good St I B t q
  have hcond : Joined (setup X) q.1.1.1.1 t.1.1.1 ∧ good q.1.1.1.1 ∧ good t.1.1.1 ∧
      LiftCond (setup X) St I q.1.1 t.1 :=
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, P263.lift_of_ne q.2⟩
  have he := P263.summandsF_holds (setup X) good (kComp X k) (V_positive_or_zero X) St I
    q.1.1 t.1
  rw [ite_eq_left hcond] at he
  have hP := prod_filter_enum I (grp (state q.1) \ grp (state t))
    (joined_difference (setup X) _ _ hsupp.1) (nu (setup X))
  have h1 : term X k good St I B t q.1 =
      ‖kComp X k (state q.1) (state t)‖ * (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
          nu (setup X) ((key X k good St I B t q).2 i).1 := by
    unfold term
    rw [he, hP]
    rfl
  have hw : wt X I B t (key X k good St I B t q) =
      (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) ((key X k good St I B t q).2 i).1 :=
    ite_eq_left (key_exc X k good St I B t q)
  have hk : ‖kComp X k (state q.1) (state t)‖ ≤ H := hn _ _ _ _ _
  have hN : (0 : ℝ) ≤ (((X.J : ℝ) + 1) ^ X.K)⁻¹ := by positivity
  have hP1 : 0 ≤ ∏ i ∈ I, (Vb X i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (V_positive_or_zero X i))
  have hP2 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      nu (setup X) ((key X k good St I B t q).2 i).1 :=
    Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
  rw [h1, hw, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk hN) hP1) hP2

/-- Only the active rows contribute to the column sum. -/
theorem restrict :
    (∑ q : QuadB (setup X) B, term X k good St I B t q) =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 := by
  let fs := Finset.univ.filter (fun q : QuadB (setup X) B =>
    MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 ≠ 0)
  have hsub : (∑ q ∈ fs, term X k good St I B t q) =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 :=
    Finset.sum_subtype fs (by intro q; simp [fs]) (term X k good St I B t)
  rw [← hsub]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q _ hq
  have hz : MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 = 0 :=
    by simpa [fs] using hq
  simp [term, hz]

/-- Summing over keys: each key carries at most `N0` active rows. -/
theorem fiber_sum (H N0 : ℝ) (hH : 0 ≤ H)
    (hn : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H)
    (hcard : ∀ c : Omissions (setup X) (state t) × Arrivals (setup X),
      (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) ≤ N0) :
    ∑ q : Active X k good St I B t, term X k good St I B t q.1 ≤
      H * N0 * ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c := by
  calc
    ∑ q : Active X k good St I B t, term X k good St I B t q.1
        ≤ ∑ q : Active X k good St I B t, H * wt X I B t (key X k good St I B t q) :=
      Finset.sum_le_sum (fun q _ => term_le X k good St I B t H hn q)
    _ = ∑ c : Omissions (setup X) (state t) × Arrivals (setup X),
          (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) *
            (H * wt X I B t c) := by
      rw [← Fintype.sum_fiberwise (key X k good St I B t)]
      apply Finset.sum_congr rfl
      intro c _
      calc
        (∑ q : {q : Active X k good St I B t // key X k good St I B t q = c},
            H * wt X I B t (key X k good St I B t q.1))
          = ∑ _q : {q : Active X k good St I B t // key X k good St I B t q = c},
              H * wt X I B t c :=
            Finset.sum_congr rfl (fun q _ => congrArg (fun x => H * wt X I B t x) q.property)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), N0 * (H * wt X I B t c) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_right (hcard c) (mul_nonneg hH (wt_nonneg X I B t c))
    _ = H * N0 * ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- The sum over keys written with the key type of the frozen statement. Its `Fintype` instance is left
arbitrary (the frozen statement's instance decides `band p = i` classically), and all instances agree. -/
theorem sum_conv
    (inst : Fintype (((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
      ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}))) :
    (∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c) =
      @Finset.sum (((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
          ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i})) ℝ _ (@Finset.univ _ inst)
        (fun c => if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
            (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
              ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
          else 0) := by
  obtain rfl : inst = (inferInstance : Fintype (Omissions (setup X) (state t) × Arrivals (setup X))) :=
    Subsingleton.elim _ _
  rfl

end

/-- `B2Pieces.ColReduce` (n44). -/
theorem colReduce : B2Pieces.ColReduce := by
  intro X k good f H T N0 hB hf hgood hN0 hn hs hcount B St I hI t
  have hH : 0 ≤ H := (norm_nonneg _).trans (hn e1 e1 1 1 1)
  have hac := active_count X k good St I B t f T N0 hB hf hgood hN0 hs hcount hI
  have hfs := fiber_sum X k good St I B t H N0 hH hn hac
  rw [show colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 from restrict X k good St I B t]
  refine hfs.trans (le_of_eq ?_)
  refine congrArg (fun x => H * N0 * x) ?_
  exact sum_conv X I B t _

end B2Pieces.ColReducePf
end


-- 原模块 BoxPinsProof
section
namespace Box

theorem dz_of_round (x : ℝ) (n : ℤ)
    (hlo : (n : ℝ) - 1 / 2 ≤ x) (hhi : x < (n : ℝ) + 1 / 2) :
    Dirty.dZ x = |x - (n : ℝ)| := by
  unfold Dirty.dZ
  rw [round_eq_iff.mpr ⟨hlo, hhi⟩]

theorem strip_pins (X : Dirty.Data) (zStar : X.Zz.Pos)
    (hz : zStar.val = Count.e1) (hp : X.Zz.points = fixturePoints) :
    InStrip X zStar 2 1024 1 Count.e1 ∧
    InStrip X zStar 2 1024 1 (1, 2) ∧
    ¬ InStrip X zStar 3 1024 1 (1, 2) ∧
    ¬ InStrip X zStar 2 1024 0 (1, 2) ∧
    ¬ InStrip X zStar 2 1024 1 (1, 4) := by
  norm_num [InStrip, hz, hp, fixturePoints, Count.det, Count.e1]

theorem defsPins : DefsPins := by
  have h15 : Dirty.dZ ((1 : ℝ) / 5) = (1 : ℝ) / 5 := by
    rw [dz_of_round _ 0 (by norm_num) (by norm_num)]
    norm_num
  have h35 : Dirty.dZ ((3 : ℝ) / 5) = (2 : ℝ) / 5 := by
    rw [dz_of_round _ 1 (by norm_num) (by norm_num)]
    norm_num
  have h1 : Dirty.dZ (5 * ((1 : ℝ) / 5)) = 0 := by
    norm_num [Dirty.dZ]
  unfold DefsPins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, h35, h1, ?_, strip_pins⟩
  · norm_num [latticePoint]
  · norm_num [latticeLength, latticePoint]
  · norm_num [latticeLength, latticePoint, Real.sqrt_div]
  · norm_num [boxConstant]
  · norm_num [boxConstant]
  · norm_num [fixtureMatrix, Matrix.det_fin_two]
  · norm_num [act, fixtureMatrix, Count.e1]
  · norm_num [act, fixtureMatrix]
  · norm_num [Count.det]
  · norm_num [act, fixtureMatrix, Count.det]
  · norm_num [fixturePoints, Count.e1]

end Box
end


-- 略去不参与主证明的 Box 非空性示例。
-- 原模块 PinsReviewB2
section
namespace BoxB2

theorem reviewed_pins : B2Pins := by
  unfold B2Pins CxB2
  norm_num

end BoxB2
end


-- 原模块 AuditBox
section
/-!
Outside audit of Box, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order). Nothing is assumed.
-/

namespace AuditBox

-- B1 (n9) from n31, n34, n35
theorem detIdentity : BoxPieces.DetIdentity := BoxPieces.detIdentity
theorem stripTransport : BoxPieces.StripTransport := BoxPieces.stripTransport
theorem l2 : L2.Main := L2.main
theorem b1 : Box.B1 := BoxRootL2.root detIdentity stripTransport l2

-- B3 (n15) from n13, n14
theorem sumBound : BoxB3.SumBound := BoxB3.sumBound
theorem gramBound : BoxB3.GramBound := BoxB3.gramBound_proof
theorem b3 : BoxB3.Main := BoxB3.main_of sumBound gramBound

-- B2 (n25) from n23, n24; n23 from n42, n43, n44; n24 from n23
theorem countLine : B2Pieces.CountLine := CountLineProof.main
theorem weightBound : B2Pieces.WeightBound := B2Weight314.main
theorem colReduce : B2Pieces.ColReduce := B2Pieces.ColReducePf.colReduce
theorem b2Col : BoxB2.B2Col := B2Pieces.ColRoot.b2Col countLine weightBound colReduce
theorem b2Row : BoxB2.B2Row := B2Pieces.RowMirror.b2Row b2Col
theorem b2 : BoxB2.B2 := BoxB2.b2_of_halves b2Col b2Row

end AuditBox
end


-- 原模块 AuditBoxCompose
section
/-!
Outside audit of Box, part 2: the three closed LWW stages composed.

* `cc_nonneg`, `cx_nonneg`: the constant `CxB2` is nonnegative under the hypotheses of `DirtyNorm`
 (the kernel bound forces `Cc ≥ 0`).
* `dirtyNorm_closed`: (eq:dirtynorm) for every mask pair `(St, I) ≠ (∅, ∅)`, on the paper's matrix
 (goodness `Good X k`, kernel `kPsi`), from Dirty's `DirtyNorm` with its two named comparison
 hypotheses supplied by Box's `B2Col` and `B2Row`. No named hypothesis is left; the constant is
 `16 ηm² ψm max(1, v0⁻¹)^K √(K+1) + 16 (2Ct+1) Cc + CxB2 K v0 Ct Cc`.
* `moment_bound_clean_only`: the starting inequality of thm:moment (lines 815–817) from the three stages,
 whose only remaining matrix input is the clean bound `IsBound M_B^{∅,∅} cClean` (lem:clean).
Every term is a closed proof; nothing is assumed beyond the displayed hypotheses.
-/

open Reg Count Dirty

namespace AuditBoxCompose

theorem cc_nonneg (k : Kern) (L A0 Cc : ℝ) (hY : 1 ≤ k.Y) (hL : 0 < L)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) :
    0 ≤ Cc := by
  have h0 := le_trans (norm_nonneg _) (hcc (0, 0) (0, 0) 0 0 0)
  have hLp : 0 < L ^ (3 * A0) := Real.rpow_pos_of_pos hL _
  have hYp : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  by_contra hneg
  push Not at hneg
  have : Cc * L ^ (3 * A0) / k.Y < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hLp) hYp
  linarith

theorem cx_nonneg (K : ℕ) (v0 Ct Cc : ℝ) (hCt : 0 ≤ Ct) (hCc : 0 ≤ Cc) :
    0 ≤ BoxB2.CxB2 K v0 Ct Cc := by
  unfold BoxB2.CxB2
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) (by positivity))
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

theorem dirtyNorm_closed (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct : ℝ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (B : ℕ) (hB : 1 ≤ B)
    (heps : (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    ∀ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) →
      IsBound (MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) St I B)
        ((16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) +
            16 * (2 * Ct + 1) * Cc + BoxB2.CxB2 X.K v0 Ct Cc) *
          (Real.sqrt ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            (B : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))))) :=
  AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) (Good X k)
    hBand hv0 hV hf hw hη hψ (fun s hs => hs.2) hY hL hCt
    (cx_nonneg X.K v0 Ct Cc hCt (cc_nonneg k L A0 Cc hY hL hcc)) hcc hct B hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct B St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct B St I hSt s)

theorem moment_bound_clean_only (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    ‖moment (setup X) (AuditCompose.AAA X k) R‖ ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) *
        AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) R) ^ (2 * R) :=
  AuditCompose.moment_bound X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) cClean R
    hBand hv0 hV hf hw hη hψ hY hL hCt
    (cx_nonneg X.K v0 Ct Cc hCt (cc_nonneg k L A0 Cc hY hL hcc)) hcc hct hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hSt s)
    hclean

end AuditBoxCompose
end


-- 原模块 CleanC1
section
/-!
# C1: the Fourier core of the paper, lines 763–769

Only definitions and two closed statements. The imports are byte-identical to the
closed Box files: BoxB3 5743648514bb3ed3..., RegDefs cb2fcd4ea9c8d812....
`BoxB3.NormBound` is a named hypothesis, not a newly assumed analytic estimate.

All real powers below are `Real.rpow`. The constant is fixed before all data and
depends only on Cb, G0, G1. Positivity of those three numbers is not added as a
hypothesis: Cb > 0 and G0,G1 >= 0 follow from `Hyp`.

Every division uses Lean's total field division. In `Hyp`, Y >= 1; the rational
approximation denominators k are >= 1; the tail parameter V is > 0. Thus none of
these denominators can vanish in the asserted bound. Outside these hypotheses,
division by zero is zero, including the argument of psi in `kernel` when Y = 0.
The zero conventions and representative values are conclusions in `C1`.
-/

open MeasureTheory

namespace CleanC1

/-- Chosen before the data Y,L,A0,A1,A2,theta,psi,g. -/
noncomputable def C1const (Cb G0 G1 : ℝ) : ℝ :=
  160 * (Cb + 1) * G0 + 18 * Cb * G1

/-- Integer determinant, with the paper's row/column orientation. -/
def det (k l : ℤ × ℤ) : ℤ := k.1 * l.2 - k.2 * l.1

/-- The actual integer rectangle, including its boundary. -/
abbrev R (A1 A2 : ℝ) := (BoxB3.symBox A1) × (BoxB3.symBox A2)

/-- The kernel before restriction to the finite rectangle. -/
noncomputable def kernel (Y theta : ℝ) (psi : ℝ → ℝ) (k l : ℤ × ℤ) : ℂ :=
  (psi ((det k l : ℝ) / Y) : ℂ) * BoxB3.e (theta * (det k l : ℝ))

/-- The matrix whose Euclidean operator norm is to be bounded. -/
noncomputable def W (Y theta A1 A2 : ℝ) (psi : ℝ → ℝ) :
    Matrix (R A1 A2) (R A1 A2) ℂ :=
  fun k l => kernel Y theta psi ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ))

/-- Outside M1, with every reduced rational of the stated denominator range. -/
def Outside (L A0 Y theta : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.rpow L A0 →
    ∀ h : ℤ, Int.gcd h (k : ℤ) = 1 →
      2 * Real.rpow L A0 / Y < BoxB3.dZ (theta - (h : ℝ) / (k : ℝ))

/-- The representation and its two quantitative integrability bounds.
The tail is a Lebesgue set integral over the strict inequality |v| > V. -/
def FourierHyp (psi : ℝ → ℝ) (g : ℝ → ℂ) (G0 G1 : ℝ) : Prop :=
  Integrable g ∧
  (∀ s : ℝ, (psi s : ℂ) = ∫ v : ℝ, g v * BoxB3.e (v * s)) ∧
  (∫ v : ℝ, ‖g v‖) ≤ G0 ∧
  (∀ V : ℝ, 0 < V → (∫ v in {v : ℝ | V < |v|}, ‖g v‖) ≤ G1 / V)

/-- All the data hypotheses of C1, with no operator-bound hypothesis hidden here. -/
def Hyp (Cb G0 G1 Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ) : Prop :=
  1 ≤ Y ∧ 1 ≤ L ∧ 0 < A0 ∧ 1 ≤ A1 ∧ 1 ≤ A2 ∧
  A1 * A2 ≤ Cb * Y ∧
  A1 ≤ Cb * Real.rpow Y (4 / 5 : ℝ) ∧
  A2 ≤ Cb * Real.rpow Y (4 / 5 : ℝ) ∧
  Outside L A0 Y theta ∧ FourierHyp psi g G0 G1

/-- The requested decay factor, with the exact exponent -1/10. -/
noncomputable def decay (Y L A0 : ℝ) : ℝ :=
  Real.rpow L (-A0) * Real.log (2 * Y) +
    Real.rpow Y (-(1 / 10 : ℝ)) * Real.log (2 * Y)

/-- C1, including closed pins and the tensor identity linking the reused Vmat.
The bound is conditional only on the previously closed BoxB3.NormBound and Hyp.
Pins are conclusions, never assumptions. -/
def C1 : Prop :=
  (C1const 1 2 2 = 676 ∧ C1const 0 0 0 = 0 ∧ C1const (1 / 2) 2 2 = 498 ∧
    det (1, 0) (0, 1) = 1 ∧ det (0, 1) (1, 0) = -1 ∧ det (0, 0) (1, 1) = 0 ∧
    Fintype.card (R 1 1) = 9 ∧ Fintype.card (R 0 0) = 1 ∧
    (∀ x : ℝ, x / 0 = 0 ∧ x * (0 : ℝ)⁻¹ = 0) ∧
    (∀ (theta : ℝ) (psi : ℝ → ℝ) (k l : ℤ × ℤ),
      kernel 0 theta psi k l = (psi 0 : ℂ) * BoxB3.e (theta * (det k l : ℝ))) ∧
    (∀ L A0 : ℝ, decay 0 L A0 = 0) ∧ decay 1 1 1 = 2 * Real.log 2 ∧
    Outside 1 1 8 (1 / 2) ∧ ¬ Outside 1 1 4 (1 / 2) ∧
    (∀ (xi A1 A2 : ℝ) (k l : R A1 A2),
      BoxB3.e (xi * (det ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ)) : ℝ)) =
        BoxB3.Vmat xi A1 A2 k.1 l.2 * star (BoxB3.Vmat xi A1 A2 l.1 k.2))) ∧
  (BoxB3.NormBound →
    ∀ (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ),
      Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g →
      Reg.IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0))

/-- An explicit integrable, real, even function, valued in C. -/
noncomputable def gExample (v : ℝ) : ℂ :=
  if |v| ≤ 1 then 1 else 0

/-- The real part is definitionally real; FourierHyp still requires proving that
the full complex integral equals this real part, i.e. its imaginary part is zero. -/
noncomputable def psiExample (s : ℝ) : ℝ :=
  (∫ v : ℝ, gExample v * BoxB3.e (v * s)).re

/-- All data hypotheses at an explicit instance; the named BoxB3 theorem is
already closed in its source stage. This statement has no hypotheses.
The example need not be compactly supported in s: C1 does not require that. -/
def C1NonVac : Prop :=
  gExample 0 = 1 ∧ gExample 1 = 1 ∧ gExample (-1) = 1 ∧ gExample 2 = 0 ∧
  (∀ s : ℝ, (∫ v : ℝ, gExample v * BoxB3.e (v * s)).im = 0) ∧
  Hyp 1 2 2 8 1 1 1 1 (1 / 2) psiExample gExample ∧
  psiExample 0 = 2 ∧ (∃ s : ℝ, psiExample s ≠ 0) ∧
  (∀ k : R 1 1, W 8 (1 / 2) 1 1 psiExample k k = 2) ∧
  (∃ k l : R 1 1, W 8 (1 / 2) 1 1 psiExample k l ≠ 0)

end CleanC1
end

#print axioms AuditBox.b1
#print axioms AuditBox.b2
#print axioms AuditBox.b3
#print axioms AuditBoxCompose.moment_bound_clean_only
