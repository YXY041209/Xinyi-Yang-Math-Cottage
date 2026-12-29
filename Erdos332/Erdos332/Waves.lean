module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-! ## H　局部波与精确弧长 -/

noncomputable section WaveAppendix

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

abbrev T := AddCircle (1 : ℝ)
abbrev Cx := C(T, ℂ)
abbrev χ (n : ℤ) : Cx := fourier n
abbrev m : Measure T := AddCircle.haarAddCircle

def power (F : Finset ℕ) (z : ℕ → ℂ) (x : T) : ℂ :=
  let p := ∑ a ∈ F, z a * χ a x
  p * conj p

def moment (F : Finset ℕ) (z : ℕ → ℂ) (f : Cx) : ℂ :=
  (F.card : ℂ)⁻¹ * ∫ x, f x * power F z x ∂m

def phases : Set ℂ := {1, -1, Complex.I, -Complex.I}

def Realized (A : Set ℕ) (μ : Measure T) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ (F : ℕ → Finset ℕ) (z : ℕ → ℕ → ℂ),
    (∀ j, (F j).Nonempty ∧ ↑(F j) ⊆ A ∧ ∀ a ∈ F j, z j a ∈ phases) ∧
    Tendsto (fun j => (F j).card) atTop atTop ∧
    ∀ f : Cx, Tendsto (fun j => moment (F j) (z j) f) atTop (𝓝 (∫ x, f x ∂μ))

theorem m_char (n : ℤ) :
    (∫ x, χ n x ∂m) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm, χ, m] using h

theorem phases_norm {z : ℂ} (h : z ∈ phases) : ‖z‖ = 1 := by
  simp [phases] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem expand_power (F : Finset ℕ) (z : ℕ → ℂ) (d : ℤ) (x : T) :
    χ (-d) x * power F z x =
      ∑ p ∈ F ×ˢ F, z p.1 * conj (z p.2) * χ ((p.1 : ℤ) - p.2 - d) x := by
  rw [Finset.sum_product]
  simp only [power, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [χ, sub_eq_add_neg, fourier_add, fourier_neg]
  ring

theorem moment_char (F : Finset ℕ) (z : ℕ → ℂ) (d : ℤ) :
    moment F z (χ (-d)) =
    (F.card : ℂ)⁻¹ * ∑ p ∈ (F ×ˢ F).filter (fun p => (p.1 : ℤ) - p.2 = d),
      z p.1 * conj (z p.2) := by
  unfold moment
  simp_rw [expand_power]
  rw [integral_finsetSum]
  · rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [integral_const_mul, m_char]
    simp [sub_eq_zero, mul_ite]
  · intro p _
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (χ _).continuous
    · exact HasCompactSupport.of_compactSpace _

theorem moment_bound {A : Set ℕ} {d : ℤ}
    (hd : d ∉ D_A A) :
    ∃ M : ℝ, ∀ (F : Finset ℕ) (z : ℕ → ℂ), ↑F ⊆ A → (∀ a ∈ F, z a ∈ phases) →
      ‖moment F z (χ (-d))‖ ≤ (F.card : ℝ)⁻¹ * M := by
  have hs : Set.Finite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d} :=
    Set.not_infinite.mp hd
  refine ⟨hs.toFinset.card, ?_⟩
  intro F z hF hz
  rw [moment_char, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let s := (F ×ˢ F).filter (fun p => (p.1 : ℤ) - p.2 = d)
  have sub : s ⊆ hs.toFinset := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact hs.mem_toFinset.mpr ⟨hF ha,hF hb,he⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
      simp [phases_norm (hz _ ha), phases_norm (hz _ hb)]
    _ = (s.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card sub

theorem character_zero {A : Set ℕ} {μ : Measure T} (hμ : Realized A μ)
    {d : ℤ} (hd : d ∉ D_A A) : (∫ x, χ (-d) x ∂μ) = 0 := by
  obtain ⟨_,F,z,hF,ht,hm⟩ := hμ
  obtain ⟨M,hM⟩ := moment_bound hd
  have ht' : Tendsto (fun j => ((F j).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hl := ht'.inv_tendsto_atTop.const_mul M
  have h0 : Tendsto (fun j => moment (F j) (z j) (χ (-d))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => hM (F j) (z j) (hF j).2.1 (hF j).2.2)
    simpa [mul_comm] using hl
  exact tendsto_nhds_unique (hm _) h0

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

def avg (μ : Measure T) [IsProbabilityMeasure μ] : Cx →ₗ[ℂ] ℂ where
  toFun g := ∫ x, g x ∂μ
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    apply integral_add
    · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  map_smul' a f := by
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply] using
      integral_const_mul (μ := μ) a (fun x => f x)

theorem avg_le (μ : Measure T) [IsProbabilityMeasure μ] (g : Cx) :
    ‖avg μ g‖ ≤ ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => g x)
    (ae_of_all μ g.norm_coe_le_norm)
  simpa [avg] using h

def delta (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Cx →ₗ[ℂ] ℂ :=
  (avg μ - avg m) + Complex.I • (avg ν - avg m)

theorem delta_le (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Cx) : ‖delta μ ν g‖ ≤ 4 * ‖g‖ := by
  simp only [delta, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, one_mul]
  have h₁ := (norm_sub_le (avg μ g) (avg m g)).trans (add_le_add (avg_le μ g) (avg_le m g))
  have h₂ := (norm_sub_le (avg ν g) (avg m g)).trans (add_le_add (avg_le ν g) (avg_le m g))
  linarith

theorem delta_char {A : Set ℕ} {μ ν : Measure T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Realized A μ) (hν : Realized A ν)
    {d : ℤ} (hd : d ∉ D_A A) : delta μ ν (χ (-d)) = 0 := by
  by_cases h : d = 0
  · subst d
    simp [delta, avg, χ]
  · have hm : avg m (χ (-d)) = 0 := by
      change (∫ x, χ (-d) x ∂m) = 0
      rw [m_char]; simp [h]
    have h₁ : avg μ (χ (-d)) = 0 := character_zero hμ hd
    have h₂ : avg ν (χ (-d)) = 0 := character_zero hν hd
    simp [delta, h₁, h₂, hm]

theorem bump {U : Set T} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ g : Cx, (∀ x, x ∉ U → g x = 0) ∧ avg m g ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf,hx',hb⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr (by simpa using hx))
  have hpos : 0 < ∫ y, f y ∂m := by
    apply f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun a => (hb a).1) (x := x)
    have h1 : f x = 1 := hx' (Set.mem_singleton x)
    simp [h1]
  refine ⟨⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, ?_, ?_⟩
  · intro a ha
    have h : f a = 0 := hf ha
    change (f a : ℂ) = 0
    simp [h]
  · change (∫ y, (f y : ℂ) ∂m) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hpos.ne'

theorem approx (g : Cx) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (Set.range χ), ‖g - p‖ < ε := by
  have h : g ∈ (Submodule.span ℂ (Set.range χ)).topologicalClosure := by
    rw [show (Submodule.span ℂ (Set.range χ)).topologicalClosure = ⊤ from
        span_fourier_closure_eq_top]
    trivial
  change g ∈ closure (↑(Submodule.span ℂ (Set.range χ)) : Set Cx) at h
  obtain ⟨p,hp,hgp⟩ := Metric.mem_closure_iff.mp h ε hε
  exact ⟨p,hp,by rwa [← dist_eq_norm]⟩

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

/-- 两个概率测度在同一开集上的余弦和正弦扰动，合并写成复数积分等式。 -/
def LocalWaves (P : Measure T → Prop) : Prop :=
  ∃ (U : Set T) (η : ℝ), IsOpen U ∧ U.Nonempty ∧ 0 < η ∧
    ∀ k : ℤ, ∃ (μ ν : Measure T) (hm : IsProbabilityMeasure μ) (hn : IsProbabilityMeasure ν),
      P μ ∧ P ν ∧ ∀ f : Cx, (∀ x, x ∉ U → f x = 0) →
        @delta μ ν hm hn f = (η : ℂ) * avg m (f * χ k)

open Metric in
def Window (P : Measure T → Prop) (c : T) (l : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ k : ℤ, ∃ (μ ν : Measure T) (hm : IsProbabilityMeasure μ)
    (hn : IsProbabilityMeasure ν), P μ ∧ P ν ∧
      ∀ f : Cx, (∀ x, x ∉ ball c (l/2) → f x = 0) →
        @delta μ ν hm hn f = (η : ℂ) * avg m (f * χ k)

def width (P : Measure T → Prop) :=
  sSup (insert (0:ℝ) {l | 0 < l ∧ l ≤ 1 ∧ ∃ c, Window P c l})

open Classical in
def boxCount (D : Set ℤ) (z : ℤ) (N : ℕ) : ℕ :=
  ((Ico z (z+N)).filter (· ∈ D)).card

def lowerDensity (D : Set ℤ) : ℝ :=
  sSup {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)}

theorem shift_char (k n : ℤ) : χ (-k) * χ n = χ (-(k-n)) := by
  ext x
  change fourier (-k) x * fourier n x = fourier (-(k-n)) x
  rw [← fourier_add, show -k+n = -(k-n) by omega]

def Kills (p : Cx) (R : ℕ) : Prop :=
  ∀ (L : Cx →ₗ[ℂ] ℂ) (k : ℤ),
    (∀ d : ℤ, k - R ≤ d → d ≤ k + R → L (χ (-d)) = 0) →
    L (χ (-k) * p) = 0

theorem band {p : Cx} (hp : p ∈ Submodule.span ℂ (Set.range χ)) :
    ∃ R : ℕ, Kills p R := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    refine ⟨n.natAbs, ?_⟩
    intro L k h
    rw [shift_char]
    exact h _ (by omega) (by omega)
  | zero =>
    refine ⟨0, ?_⟩
    intro L k _
    simp
  | add x y _ _ ihx ihy =>
    obtain ⟨a,ha⟩ := ihx
    obtain ⟨b,hb⟩ := ihy
    refine ⟨a+b, ?_⟩
    intro L k h
    rw [mul_add, map_add, ha L k (fun d h₁ h₂ => h d (by omega) (by omega)),
      hb L k (fun d h₁ h₂ => h d (by omega) (by omega)), zero_add]
  | smul a x _ ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨R, ?_⟩
    intro L k h
    rw [mul_smul_comm, map_smul, hR L k h, smul_zero]

theorem unshift (k : ℤ) (g : Cx) : χ (-k) * g * χ k = g := by
  have h : χ (-k) * χ k = 1 := by
    ext x
    change fourier (-k) x * fourier k x = 1
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  rw [mul_right_comm,h,one_mul]

theorem bounded_of_waves {P : Measure T → Prop} {D : Set ℤ}
    (vanish : ∀ μ ν : Measure T, ∀ hm : IsProbabilityMeasure μ, ∀ hn : IsProbabilityMeasure ν,
      P μ → P ν → ∀ d : ℤ, d ∉ D → @delta μ ν hm hn (χ (-d)) = 0)
    (waves : LocalWaves P) : HasBoundedGaps D := by
  obtain ⟨U, η, ho, hu, hη, h⟩ := waves
  obtain ⟨g,hg,hg0⟩ := bump ho hu
  have hpos : 0 < η * ‖avg m g‖ := mul_pos hη (norm_pos_iff.mpr hg0)
  obtain ⟨p,hp,he⟩ := approx g (show 0 < η * ‖avg m g‖ / 4 by positivity)
  obtain ⟨R,hR⟩ := band hp
  refine ⟨2*R+1, by omega, ?_⟩
  intro z
  let k := z + R
  obtain ⟨μ,ν,hm,hn,hμ,hν,hw⟩ := h k
  let : IsProbabilityMeasure μ := hm
  let : IsProbabilityMeasure ν := hn
  by_contra! hgap
  have hkill : delta μ ν (χ (-k) * p) = 0 := by
    apply hR
    intro d h₁ h₂
    apply vanish μ ν hm hn hμ hν
    intro hd
    have := hgap d hd
    dsimp [k] at h₁ h₂
    omega
  have hw' := hw (χ (-k) * g) (by
    intro x hx
    rw [ContinuousMap.mul_apply,hg x hx,mul_zero])
  rw [unshift] at hw'
  have hest := delta_le μ ν (χ (-k) * (g - p))
  have hsmall : ‖χ (-k) * (g-p)‖ ≤ ‖g - p‖ := by
    apply (norm_mul_le _ _).trans
    rw [show ‖χ (-k)‖ = 1 from fourier_norm _, one_mul]
  rw [mul_sub, map_sub, hkill, sub_zero, hw', norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hη] at hest
  rw [mul_sub] at hsmall
  linarith only [he,hest,hsmall]

def answer (A : Set ℕ) : Prop := LocalWaves (Realized A)

theorem erdos_332 (A : Set ℕ) : answer A → HasBoundedGaps (D_A A) :=
  bounded_of_waves (fun _ _ _ _ hμ hν _ hd => delta_char hμ hν hd)

theorem erdos_332_joint {ι : Type*} (A : ι → Set ℕ)
    (h : LocalWaves (fun μ => ∀ i, Realized (A i) μ)) :
    HasBoundedGaps (⋂ i, D_A (A i)) := by
  apply bounded_of_waves _ h
  intro μ ν hm hn hμ hν d hd
  simp only [Set.mem_iInter, not_forall] at hd
  obtain ⟨i,hi⟩ := hd
  exact delta_char (hμ i) (hν i) hi

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

def tick (n d : ℤ) : ℂ := if d = n then 1 else 0

def corr (F : Finset ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ F, ∑ b ∈ F, tick n ((a : ℤ)-b)

def pattern (n d : ℤ) : ℂ :=
  2 * tick n 0 + tick n d + tick n (-d)

theorem one_moment (F : Finset ℕ) (n : ℤ) :
    moment F (fun _ => 1) (χ (-n)) = (F.card : ℂ)⁻¹ * corr F n := by
  rw [moment_char, sum_filter, sum_product]
  simp only [corr, tick, map_one, mul_one]

theorem corr_insert (F : Finset ℕ) (a : ℕ) (ha : a ∉ F) (n : ℤ) :
    corr (insert a F) n = corr F n + tick n 0 +
      ∑ b ∈ F, (tick n ((a : ℤ)-b) + tick n ((b : ℤ)-a)) := by
  unfold corr
  simp only [sum_insert ha, sub_self, sum_add_distrib]
  ring

theorem far_pair {A : Set ℕ} {d : ℤ} (hd : d ∈ D_A A) (B : ℕ) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d ∧ B < a ∧ B < b := by
  have hinf : Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = d} := hd
  let N := B + d.natAbs + 1
  obtain ⟨⟨a,b⟩,hp,hn⟩ := hinf.exists_notMem_finset (range N ×ˢ range N)
  obtain ⟨ha,hb,he⟩ := hp
  simp only [mem_product,mem_range,N] at hn
  dsimp at ha hb he
  exact ⟨a,b,ha,hb,he,by omega,by omega⟩

theorem packet {A : Set ℕ} {d : ℤ} (hd : d ∈ D_A A) (hd0 : d ≠ 0) (R j : ℕ) :
    ∃ F : Finset ℕ, ↑F ⊆ A ∧ F.card = 2*j ∧
      ∀ n : ℤ, n.natAbs ≤ R → corr F n = (j : ℂ) * pattern n d := by
  induction j with
  | zero =>
    exact ⟨∅,by simp,by simp,fun n _ => by simp [corr]⟩
  | succ j ih =>
    obtain ⟨F,hF,hc,hcorr⟩ := ih
    obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := far_pair hd (F.sup id + R)
    have hsup (x : ℕ) (hx : x ∈ F) : x ≤ F.sup id := le_sup (f := id) hx
    have ha' : a ∉ F := fun h => by have := hsup a h; omega
    have hb' : b ∉ F := fun h => by have := hsup b h; omega
    have hba : b ∉ insert a F := by simp [hb',show b ≠ a by omega]
    refine ⟨insert b (insert a F), ?_, ?_, ?_⟩
    · intro i hi
      simp only [mem_coe,mem_insert] at hi
      rcases hi with rfl | rfl | hi
      · exact hb
      · exact ha
      · exact hF hi
    · rw [card_insert_of_notMem hba, card_insert_of_notMem ha',hc]
      omega
    · intro n hn
      have far (y : ℕ) (hy : F.sup id + R < y) :
          ∑ x ∈ F, (tick n ((y : ℤ)-x) + tick n ((x : ℤ)-y)) = 0 := by
        apply sum_eq_zero
        intro x hx
        have := hsup x hx
        simp [tick,show (y : ℤ)-x ≠ n by omega,show (x : ℤ)-y ≠ n by omega]
      rw [corr_insert _ b hba, corr_insert _ a ha', sum_insert ha', far a h₁,
        far b h₂, hcorr n hn, he, show (b : ℤ)-a = -d by omega]
      simp only [pattern,Nat.cast_succ]
      ring
end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

def dens (d : ℤ) (x : T) : ℝ := 1 + (χ d x).re

theorem dens_cont (d : ℤ) : Continuous (dens d) :=
  continuous_const.add (Complex.continuous_re.comp (χ d).continuous)

theorem dens_pos (d : ℤ) (x : T) : 0 ≤ dens d x := by
  have h := Complex.abs_re_le_norm (χ d x)
  rw [show ‖χ d x‖ = 1 from Circle.norm_coe _] at h
  unfold dens
  linarith [neg_le_abs (χ d x).re]

def pairMeasure (d : ℤ) : Measure T :=
  m.withDensity (fun x => ENNReal.ofReal (dens d x))

theorem pair_int (d : ℤ) (f : Cx) :
    (∫ x, f x ∂pairMeasure d) = ∫ x, (dens d x : ℂ) * f x ∂m := by
  rw [pairMeasure, integral_withDensity_eq_integral_toReal_smul
    ((dens_cont d).measurable.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (dens_pos d x), Complex.real_smul]

theorem pair_char (d n : ℤ) :
    (∫ x, χ (-n) x ∂pairMeasure d) = pattern n d / 2 := by
  have hA (t : ℤ) : Integrable (fun x => χ t x) m :=
    (χ t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (fun x => (dens d x : ℂ) * χ (-n) x) =
      fun x => (2 * χ (-n) x + χ (d - n) x + χ (-d - n) x) / 2 := by
    funext x
    simp only [dens, Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj, χ,
      sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  have hi : Integrable (fun x => 2 * χ (-n) x + χ (d - n) x) m :=
    ((hA _).const_mul _).add (hA _)
  rw [pair_int,eq,integral_div, integral_add hi (hA _),
    integral_add ((hA (-n)).const_mul (2:ℂ)) (hA (d-n)),integral_const_mul,m_char,m_char,m_char]
  simp only [pattern,tick,sub_eq_zero,neg_eq_zero,eq_comm (a := (0:ℤ))]

theorem dens_int (d : ℤ) (h : d ≠ 0) : ∫ x, dens d x ∂m = 1 := by
  have he := pair_char d 0
  rw [pair_int] at he
  simp [χ, pattern, tick, h] at he
  exact_mod_cast he

theorem pair_prob (d : ℤ) (h : d ≠ 0) : IsProbabilityMeasure (pairMeasure d) := by
  constructor
  have hi : Integrable (dens d) m :=
    (dens_cont d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [pairMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all m (dens_pos d)), dens_int d h]
  simp

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

def raw (F : Finset ℕ) (x : T) : ℂ := ∑ a ∈ F, χ a x

def weight (F : Finset ℕ) (x : T) : ℝ :=
  (F.card : ℝ)⁻¹ * ‖raw F x‖^2

theorem wt_pos (F : Finset ℕ) (x : T) : 0 ≤ weight F x := by
  unfold weight
  positivity

theorem wt_cont (F : Finset ℕ) : Continuous (weight F) := by
  have h : Continuous (raw F) := continuous_finsetSum _ (fun a _ => (χ a).continuous)
  exact continuous_const.mul (h.norm.pow 2)

def empirical (F : Finset ℕ) : Measure T :=
  m.withDensity (fun x => ENNReal.ofReal (weight F x))

theorem emp_int (F : Finset ℕ) (f : Cx) :
    (∫ x, f x ∂empirical F) = ∫ x, (weight F x : ℂ) * f x ∂m := by
  rw [empirical, integral_withDensity_eq_integral_toReal_smul
    ((wt_cont F).measurable.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (wt_pos F x), Complex.real_smul]

theorem emp_moment (F : Finset ℕ) (f : Cx) :
    (∫ x, f x ∂empirical F) = moment F (fun _ => 1) f := by
  rw [emp_int,moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h : power F (fun _ => 1) x = raw F x * conj (raw F x) := by simp [power,raw]
  rw [h,Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem emp_char {F : Finset ℕ} {d : ℤ} {j : ℕ} (hj : 0 < j)
    (hc : F.card = 2*j) (n : ℤ) (hn : corr F n = (j : ℂ) * pattern n d) :
    (∫ x, χ (-n) x ∂empirical F) = (∫ x, χ (-n) x ∂pairMeasure d) := by
  rw [emp_moment,one_moment,hc,hn,pair_char]
  push_cast
  have h : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp

theorem emp_prob {F : Finset ℕ} {d : ℤ} (hd : d ≠ 0)
    (h : (∫ x, χ (-0) x ∂empirical F) = (∫ x, χ (-0) x ∂pairMeasure d)) :
    IsProbabilityMeasure (empirical F) := by
  constructor
  have hi : Integrable (weight F) m :=
    (wt_cont F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [empirical, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all m (wt_pos F))]
  rw [emp_int,pair_char] at h
  simp [χ, pattern,tick,hd] at h
  have hw : (∫ x, weight F x ∂m) = 1 := by exact_mod_cast h
  simp [hw]

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

theorem weak_of_char {μ : Measure T} [IsProbabilityMeasure μ]
    {F : ℕ → Finset ℕ} (prob : ∀ j, IsProbabilityMeasure (empirical (F j)))
    (he : ∀ n : ℤ, ∀ᶠ j in atTop, (∫ x, χ (-n) x ∂empirical (F j)) = ∫ x, χ (-n) x ∂μ)
    (g : Cx) : Tendsto (fun j => moment (F j) (fun _ => 1) g) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have he' (p : Cx) (hp : p ∈ Submodule.span ℂ (Set.range χ)) :
      ∀ᶠ j in atTop, avg (empirical (F j)) p = avg μ p := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      filter_upwards [he (-n)] with j hj
      rw [neg_neg] at hj
      exact hj
    | zero => simp
    | add x y _ _ ha hb =>
      filter_upwards [ha,hb] with j hj hj'
      rw [map_add,map_add,hj,hj']
    | smul a x _ ha =>
      filter_upwards [ha] with j hj
      rw [map_smul,map_smul,hj]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp,hsmall⟩ := approx g (half_pos hε)
  filter_upwards [he' p hp] with j hj
  rw [dist_eq_norm,← emp_moment]
  change ‖avg (empirical (F j)) g - avg μ g‖ < ε
  have h₁ := avg_le (empirical (F j)) (g-p)
  have h₂ := avg_le μ (g-p)
  rw [map_sub,hj] at h₁
  rw [map_sub] at h₂
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (avg μ p) _)
  rw [norm_sub_rev (avg μ p)]
  linarith

theorem realize_pair {A : Set ℕ} {d : ℤ} (hd : d ∈ D_A A) (h0 : d ≠ 0) :
    Realized A (pairMeasure d) := by
  let : IsProbabilityMeasure (pairMeasure d) := pair_prob d h0
  choose F hsub hcard hc using fun j : ℕ => packet hd h0 j (j+1)
  have he (j : ℕ) (n : ℤ) (hn : n.natAbs ≤ j) :=
    emp_char (Nat.succ_pos j) (hcard j) n (hc j n hn)
  have hprob (j : ℕ) := emp_prob h0 (he j 0 (by simp))
  refine ⟨pair_prob d h0,F,(fun _ _ => 1),?_,?_,?_⟩
  · intro j
    exact ⟨card_pos.mp (by rw [hcard];omega),hsub j,fun _ _ => by simp [phases]⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    rw [hcard];omega
  · apply weak_of_char hprob
    intro n
    filter_upwards [eventually_ge_atTop n.natAbs] with j hj
    exact he j n hj

end Waves332

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Waves332

/-- 用一个连续函数检测所有整数频率。定义中不引用差值集。 -/
def Test (P : Measure T → Prop) : Prop :=
  ∃ (g : Cx) (η : ℝ), 0 < η ∧
    ∀ k : ℤ, ∃ (μ : Measure T) (h : IsProbabilityMeasure μ),
      P μ ∧ η ≤ ‖(@avg μ h - avg m) (χ (-k) * g)‖

theorem diff_char {A : Set ℕ} {μ : Measure T} [IsProbabilityMeasure μ]
    (hμ : Realized A μ) {d : ℤ} (hd : d ∉ D_A A) :
    (avg μ - avg m) (χ (-d)) = 0 := by
  by_cases h : d = 0
  · subst d
    simp [avg, χ]
  · change (∫ x, χ (-d) x ∂μ) - (∫ x, χ (-d) x ∂m) = 0
    rw [character_zero hμ hd, m_char]
    simp [h]

theorem test_suff {ι : Type*} (A : ι → Set ℕ)
    (h : Test (fun μ => ∀ i, Realized (A i) μ)) :
    HasBoundedGaps (⋂ i, D_A (A i)) := by
  obtain ⟨g,η,hη,h⟩ := h
  obtain ⟨p,hp,he⟩ := approx g (half_pos hη)
  obtain ⟨R,hR⟩ := band hp
  refine ⟨2*R+1, by omega, ?_⟩
  intro z
  let k := z + R
  obtain ⟨μ,hm,hμ,hw⟩ := h k
  let : IsProbabilityMeasure μ := hm
  by_contra! hgap
  have hkill : (avg μ - avg m) (χ (-k) * p) = 0 := by
    apply hR
    intro d h₁ h₂
    have hmiss : d ∉ ⋂ i, D_A (A i) := by
      intro hd
      have := hgap d hd
      dsimp [k] at h₁ h₂
      omega
    simp only [Set.mem_iInter, not_forall] at hmiss
    obtain ⟨i,hi⟩ := hmiss
    exact diff_char (hμ i) hi
  have hsmall : ‖χ (-k) * (g-p)‖ ≤ ‖g - p‖ := by
    apply (norm_mul_le _ _).trans
    rw [show ‖χ (-k)‖ = 1 from fourier_norm _, one_mul]
  have hest (f : Cx) : ‖(avg μ - avg m) f‖ ≤ ‖f‖ + ‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add (avg_le μ f) (avg_le m f))
  have hle := (hest (χ (-k) * (g-p))).trans (add_le_add hsmall hsmall)
  rw [mul_sub, map_sub, hkill, sub_zero] at hle
  linarith only [he,hw,hle]

theorem pair_value (d n : ℤ) [IsProbabilityMeasure (pairMeasure d)] :
    (avg (pairMeasure d) - avg m) (χ (-n)) = (tick n d + tick n (-d)) / 2 := by
  change (∫ x, χ (-n) x ∂pairMeasure d) - (∫ x, χ (-n) x ∂m) = _
  rw [pair_char,m_char]
  unfold pattern
  have ht : tick n 0 = (if -n = 0 then 1 else 0) := by
    simp only [tick,neg_eq_zero,eq_comm (a := (0:ℤ))]
  rw [ht]
  ring

def kernelTest (M : ℕ) : Cx := ∑ i ∈ range (2*M+1), χ (-(i : ℤ))

theorem pair_detect {M : ℕ} {k d : ℤ} (lo : k ≤ d) (hi : d ≤ k + 2*M)
    [IsProbabilityMeasure (pairMeasure d)] :
    (1:ℝ)/2 ≤ ‖(avg (pairMeasure d) - avg m) (χ (-k) * kernelTest M)‖ := by
  let v (i : ℕ) : ℂ := (tick (k + i) d + tick (k + i) (-d)) / 2
  have hv (i : ℕ) :
      (avg (pairMeasure d) - avg m) (χ (-k) * χ (-(i:ℤ))) = v i := by
    rw [shift_char, sub_neg_eq_add, pair_value]
  unfold kernelTest
  rw [Finset.mul_sum,map_sum]
  simp_rw [hv]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  let t := (d-k).toNat
  have ht : t ∈ range (2*M+1) := mem_range.mpr (by dsimp [t]; omega)
  have hp (i : ℕ) : 0 ≤ (v i).re := by
    unfold v tick
    split <;> split <;> norm_num
  apply le_trans _ (single_le_sum (f := fun i => (v i).re) (fun i _ => hp i) ht)
  have hd : k + t = d := by dsimp [t]; omega
  unfold v tick
  rw [hd, ite_eq_left_iff.mpr (by simp)]
  split_ifs <;> norm_num

theorem test_nec {ι : Type*} (A : ι → Set ℕ)
    (h : HasBoundedGaps (⋂ i, D_A (A i))) :
    Test (fun μ => ∀ i, Realized (A i) μ) := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨kernelTest M, 1/2, by norm_num, ?_⟩
  intro k
  obtain ⟨d,hd,hlo,hhi⟩ := h k
  obtain ⟨b,hb,hbl,hbh⟩ := h (k + M)
  have hex : ∃ a ∈ ⋂ i, D_A (A i), a ≠ 0 ∧ k ≤ a ∧ a ≤ k + 2*M := by
    by_cases h₀ : d = 0
    · exact ⟨b,hb,by omega,by omega,by omega⟩
    · exact ⟨d,hd,h₀,hlo,by omega⟩
  obtain ⟨a,ha,ha0,hl,hu⟩ := hex
  let : IsProbabilityMeasure (pairMeasure a) := pair_prob a ha0
  exact ⟨pairMeasure a, inferInstance, fun i => realize_pair (Set.mem_iInter.mp ha i) ha0,
    pair_detect hl hu⟩

theorem test_iff_joint {ι : Type*} (A : ι → Set ℕ) :
    Test (fun μ => ∀ i, Realized (A i) μ) ↔ HasBoundedGaps (⋂ i, D_A (A i)) :=
  ⟨test_suff A, test_nec A⟩

theorem test_iff (A : Set ℕ) : Test (Realized A) ↔ HasBoundedGaps (D_A A) := by
  have he : (⋂ _ : Unit, D_A A) = D_A A := by ext d; simp
  have h := test_iff_joint (fun _ : Unit => A)
  rw [he] at h
  simpa using h

end Waves332

open MeasureTheory
namespace Waves332
def problemSet (A : Set ℕ) : Set ℤ :=
  {d : ℤ | Set.Infinite {(a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d}}

def target (A : Set ℕ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ problemSet A, z ≤ s ∧ s < z + (M : ℤ)

theorem match_original (A : Set ℕ) : D_A A = problemSet A := by
  rfl

theorem literal_sufficient (A : Set ℕ) : LocalWaves (Realized A) → target A :=
  erdos_332 A

theorem literal_iff (A : Set ℕ) : Test (Realized A) ↔ target A := test_iff A

theorem local_implies_test (A : Set ℕ) : LocalWaves (Realized A) → Test (Realized A) :=
  fun h => (test_iff A).mpr (erdos_332 A h)

end Waves332

namespace Waves332

open Classical in
def bit (A : Set ℕ) (n : ℕ) := if n ∈ A then 1 else 0

def hits (A : Set ℕ) (u n : ℕ) := ∑ i ∈ range n, bit A (u+i)

/-- 每种长度的窗口都能在任意远处达到一半。 -/
def Half (A : Set ℕ) : Prop :=
  ∀ L C : ℕ, 0 < L → ∃ u ≥ C, L ≤ 2 * hits A u L

def OverHalf (A : Set ℕ) : Prop :=
  ∀ L C : ℕ, 0 < L → ∃ u ≥ C, L < 2 * hits A u L

theorem avoid {A : Set ℕ} {d : ℕ} (h : (d : ℤ) ∉ D_A A) :
    ∃ C : ℕ, ∀ n ≥ C, bit A n + bit A (n+d) ≤ 1 := by
  have hf : Set.Finite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = d} :=
    Set.not_infinite.mp h
  obtain ⟨B,hB⟩ := (hf.image Prod.snd).bddAbove
  refine ⟨B+1, ?_⟩
  intro n hn
  have hna : ¬ (n ∈ A ∧ n+d ∈ A) := by
    intro hc
    have hb : n ≤ B := hB ⟨(n+d,n),⟨hc.2,hc.1,by dsimp; omega⟩,rfl⟩
    omega
  unfold bit
  split <;> split <;> simp_all

theorem neg_repeat {A : Set ℕ} {z : ℤ} (hz : z ∈ D_A A) : -z ∈ D_A A := by
  have hi : Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = z} := hz
  apply (hi.image Prod.swap_injective.injOn).mono
  rintro _ ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
  exact ⟨hb,ha,by dsimp at he ⊢; omega⟩

theorem hits_add (A : Set ℕ) (u a b : ℕ) :
    hits A u (a+b) = hits A u a + hits A (u+a) b := by
  simp only [hits, sum_range_add, Nat.add_assoc]

def edges (A : Set ℕ) (u a b : ℕ) :=
  ∑ i ∈ range b, (bit A (u+i) + bit A (u+i+a))

theorem edges_double (A : Set ℕ) (u a b : ℕ) :
    edges A u a b + edges A u b a = 2 * hits A u (a+b) := by
  have e (i j : ℕ) : edges A u i j = hits A u j + hits A (u+i) j := by
    simp only [edges,hits,sum_add_distrib,show ∀ k, u + k + i = u + i + k from
      fun k => by omega]
  rw [e,e]
  have h₁ := hits_add A u a b
  have h₂ := hits_add A u b a
  rw [Nat.add_comm b a] at h₂
  omega

theorem edges_le {A : Set ℕ} {u a : ℕ}
    (h : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1) (b : ℕ) :
    edges A u a b ≤ b := by
  have H : edges A u a b ≤ ∑ _i ∈ range b, 1 :=
    sum_le_sum (fun i _ => h (u+i) (by omega))
  simpa using H

theorem edges_sat {A : Set ℕ} {u a b : ℕ}
    (h : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1) (he : edges A u a b = b) :
    ∀ i < b, bit A (u+i) + bit A (u+i+a) = 1 := by
  have hle : ∀ i ∈ range b, bit A (u+i) + bit A (u+i+a) ≤ 1 :=
    fun i _ => h (u+i) (by omega)
  have heq : edges A u a b = ∑ _i ∈ range b, 1 := by simpa using he
  intro i hi
  exact (sum_eq_sum_iff_of_le hle).mp heq i (mem_range.mpr hi)

theorem no_odd_cycle (f : ℕ → ℕ) (a L n : ℕ) (hL : 0 < L)
    (hmod : ((2*n+1)*a) % L = 0)
    (h : ∀ i < L, f i + f ((i+a)%L) = 1) : False := by
  have step (j : ℕ) : f ((j*a)%L) + f (((j+1)*a)%L) = 1 := by
    have ht := h ((j*a)%L) (Nat.mod_lt _ hL)
    rw [Nat.mod_add_mod] at ht
    rwa [Nat.add_mul, one_mul]
  have even (k : ℕ) : f ((2*k*a)%L) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      have := step (2*k)
      have := step (2*k+1)
      omega
  have hfinal := step (2*n)
  rw [hmod, even] at hfinal
  omega

theorem incompatible {A : Set ℕ} (hA : Half A) (q r s : ℕ)
    (hq : 0 < q) (ho : Odd r) (he : Even s)
    (ha : ((q*r : ℕ) : ℤ) ∉ D_A A) (hb : ((q*s : ℕ) : ℤ) ∉ D_A A) : False := by
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := he
  let a := q*r
  let b := q*s
  have hL : 0 < a+b := Nat.add_pos_left (Nat.mul_pos hq (by omega)) _
  obtain ⟨C,hC⟩ := avoid ha
  obtain ⟨B,hB⟩ := avoid hb
  obtain ⟨u,hu,hs⟩ := hA (a+b) (C+B) hL
  have h₁ : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1 := fun n hn => hC n (by omega)
  have h₂ : ∀ n ≥ u, bit A n + bit A (n+b) ≤ 1 := fun n hn => hB n (by omega)
  have ha' := edges_le h₁ b
  have hb' := edges_le h₂ a
  have hsum := edges_double A u a b
  have fa := edges_sat h₁ (b := b) (by omega)
  have fb := edges_sat h₂ (b := a) (by omega)
  apply no_odd_cycle (fun i => bit A (u+i)) a (a+b) (x+y) hL
  · rw [show 2*(x+y)+1 = r+s by omega]
    have hc : (r+s)*a = (a+b)*r := by unfold a b; ring
    rw [hc,Nat.mul_mod_right]
  · intro i hi
    by_cases hi' : i < b
    · rw [Nat.mod_eq_of_lt (show i+a < a+b by omega), ← Nat.add_assoc]
      exact fa i hi'
    · have hr : (i+a)%(a+b) = i-b := by
        rw [show i+a = (i-b)+(a+b) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hr, Nat.add_comm (bit A (u+i))]
      have hb'' := fb (i-b) (by omega)
      rwa [show u+(i-b)+b = u+i by omega] at hb''

theorem over_all {A : Set ℕ} (hA : OverHalf A) (z : ℤ) : z ∈ D_A A := by
  have hnat (n : ℕ) : (n : ℤ) ∈ D_A A := by
    by_contra h
    obtain ⟨B,hB⟩ := avoid h
    by_cases hn : n = 0
    · subst n
      obtain ⟨u,hu,hs⟩ := hA 1 B (by decide)
      simp [hits] at hs
      have := hB u hu
      simp only [Nat.add_zero] at this
      omega
    · obtain ⟨u,hu,hs⟩ := hA (n+n) B (by omega)
      have h1 := edges_le (A := A) (a := n) (u := u)
        (fun j hj => hB j (by omega)) n
      have h2 := edges_double A u n n
      omega
  rcases le_or_gt 0 z with hz|hz
  · simpa [Int.toNat_of_nonneg hz] using hnat z.toNat
  · simpa [Int.toNat_of_nonneg (show 0 ≤ -z by omega)] using neg_repeat (hnat (-z).toNat)

theorem half_zero {A : Set ℕ} (h : Half A) : 0 ∈ D_A A := by
  by_contra hn
  have hz : ((0:ℕ):ℤ) ∉ D_A A := by simpa using hn
  obtain ⟨B,hB⟩ := avoid hz
  obtain ⟨u,hu,hs⟩ := h 1 B (by decide)
  have h₁ := hB u hu
  simp [hits] at hs
  rw [Nat.add_zero] at h₁
  omega

theorem scaled {ι : Type*} (A : ι → Set ℕ) (S : Finset ι) (hA : ∀ i ∈ S, Half (A i))
    (q : ℕ) (hq : 0 < q) (z : ℕ) :
    ∃ n : ℕ, z ≤ n ∧ n < z + 2^S.card ∧ ∀ i ∈ S, ((q*n : ℕ) : ℤ) ∈ D_A (A i) := by
  classical
  induction S using Finset.strongInductionOn generalizing q z with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      exact ⟨z,le_rfl,by simp,by simp⟩
    have hs : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hpow : 2 ≤ 2^S.card := by
      calc
        2 = 2^1 := by simp
        _ ≤ 2^S.card := Nat.pow_le_pow_right (by decide) hs
    by_cases hm : ∀ i ∈ S, ∀ a : ℕ, ((q*(2*a+1) : ℕ) : ℤ) ∈ D_A (A i)
    · exact ⟨2*(z/2)+1,by omega,by omega,fun i hi => hm i hi (z/2)⟩
    push Not at hm
    obtain ⟨i,hi,a,ha⟩ := hm
    obtain ⟨m,hm,hm',hr⟩ := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hA j (mem_of_mem_erase hj)) (q*2) (by omega) ((z+1)/2)
    have hcard : S.card = (S.erase i).card + 1 := by rw [card_erase_of_mem hi];omega
    refine ⟨2*m,by omega,?_,?_⟩
    · rw [hcard,pow_succ]
      omega
    · intro j hj
      by_cases hji : j = i
      · subst j
        by_contra hbad
        exact incompatible (hA i hi) q (2*a+1) (2*m) hq ⟨a,rfl⟩ ⟨m, by omega⟩ ha hbad
      · rw [← mul_assoc]
        exact hr j (mem_erase.mpr ⟨hji,hj⟩)

def GapAtMost (D : Set ℤ) (M : ℕ) :=
  ∀ z : ℤ, ∃ s ∈ D, z ≤ s ∧ s < z + (M:ℤ)

theorem half_joint {ι : Type*} (A : ι → Set ℕ) (S : Finset ι) (hA : ∀ i ∈ S, Half (A i)) :
    GapAtMost {d | ∀ i ∈ S, d ∈ D_A (A i)} (2^S.card) := by
  intro z
  have hn (n : ℕ) := scaled A S hA 1 (by decide) n
  simp only [one_mul] at hn
  by_cases hz : 0 ≤ z
  · obtain ⟨m,hm,hu,hr⟩ := hn z.toNat
    exact ⟨m, hr, by omega, by omega⟩
  by_cases hu : 0 < z + ((2^S.card : ℕ):ℤ)
  · exact ⟨0, fun i hi => half_zero (hA i hi),by omega,hu⟩
  obtain ⟨m,hm,hm',hr⟩ := hn (1-z-((2^S.card : ℕ):ℤ)).toNat
  exact ⟨-(m:ℤ),fun i hi => neg_repeat (hr i hi),by omega,by omega⟩

theorem half_single {A : Set ℕ} (hA : Half A) : GapAtMost (D_A A) 2 := by
  have h := half_joint (fun _ : Unit => A) {()} (by intro _ _;exact hA)
  simpa using h

/-- 上 Banach 密度至少一半的有理逼近形式，误差为 1/(2q)。 -/
def UpperHalf (A : Set ℕ) : Prop :=
  ∀ q N : ℕ, ∃ u n : ℕ, N ≤ n ∧ q*n ≤ 2*q*hits A u n + n

/-- 上 Banach 密度严格超过一半的有理逼近形式。 -/
def UpperOverHalf (A : Set ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, ∃ u n : ℕ, N ≤ n ∧ q*n + n ≤ 2*q*hits A u n

theorem hits_le (A : Set ℕ) (u n : ℕ) : hits A u n ≤ n := by
  have h : hits A u n ≤ ∑ _i ∈ range n, 1 := by
    apply sum_le_sum
    intro i _
    unfold bit
    split <;> omega
  simpa using h

theorem tile_bound {A : Set ℕ} {L C H : ℕ} (hL : 0 < L)
    (h : ∀ u ≥ C, 2*hits A u L ≤ H) (u n : ℕ) :
    2*L*hits A u n ≤ H*n + 2*L*(C+L) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ C+L
    · exact (Nat.mul_le_mul_left (2*L) ((hits_le A u n).trans hn)).trans (Nat.le_add_left _ _)
    let p := n-L
    have hp : p < n := by dsimp [p];omega
    have hj := h (u+p) (by dsimp [p]; omega)
    have hs := ih p hp
    rw [show n = p+L by dsimp [p];omega,hits_add]
    have hmul := Nat.mul_le_mul_left L hj
    nlinarith only [hs,hmul]

theorem UpperHalf.half {A : Set ℕ} (hA : UpperHalf A) : Half A := by
  intro L C hL
  by_contra! h
  have htail (u : ℕ) (hu : u ≥ C) : 2*hits A u L ≤ L-1 := by
    have := h u hu
    omega
  obtain ⟨u,n,hn,hhi⟩ := hA (2*L) (4*L*(C+L)+1)
  have hb := tile_bound hL htail u n
  have hh : (L-1)*n+n = L*n := by rw [← Nat.succ_mul, show (L-1).succ = L by omega]
  nlinarith only [hh,hb,hn,hhi]

theorem UpperOverHalf.over {A : Set ℕ} (hA : UpperOverHalf A) : OverHalf A := by
  obtain ⟨q,hq,hA⟩ := hA
  intro L C hL
  by_contra! h
  obtain ⟨u,n,hn,hhi⟩ := hA (2*q*L*(C+L)+1)
  have hb := Nat.mul_le_mul_left q (tile_bound hL h u n)
  have hlow := Nat.mul_le_mul_left L hhi
  have hnn := Nat.mul_le_mul_right n hL
  nlinarith only [hb,hlow,hnn,hn]

theorem density_half {A : Set ℕ} (hA : UpperHalf A) : GapAtMost (D_A A) 2 :=
  half_single hA.half

theorem density_strict {A : Set ℕ} (hA : UpperOverHalf A) : D_A A = Set.univ :=
  Set.eq_univ_of_forall (over_all hA.over)

theorem density_joint {ι : Type*} (A : ι → Set ℕ) (S : Finset ι)
    (hA : ∀ i ∈ S, UpperHalf (A i)) (hB : ∀ i ∉ S, UpperOverHalf (A i)) :
    GapAtMost (⋂ i, D_A (A i)) (2^S.card) := by
  intro z
  obtain ⟨s,hs,hl,hu⟩ := half_joint A S (fun i hi => (hA i hi).half) z
  refine ⟨s,Set.mem_iInter.mpr ?_,hl,hu⟩
  intro i
  by_cases hi : i ∈ S
  · exact hs i hi
  · exact over_all (hB i hi).over s

end Waves332

open Finset
namespace Waves332

def stripe (w p : ℕ) : Set ℕ := { n | n % p < w }

theorem stripe_period (w p u : ℕ) : bit (stripe w p) (p+u) = bit (stripe w p) u := by
  have he : p + u ∈ stripe w p ↔ u ∈ stripe w p := by
    change (p + u) % p < w ↔ u % p < w
    rw [Nat.add_mod_left]
  by_cases h : u ∈ stripe w p
  · simp only [bit, ite_eq_left h, ite_eq_left (he.mpr h)]
  · simp only [bit, ite_eq_right h, ite_eq_right (mt he.mp h)]

theorem stripe_block (w p : ℕ) (hw : w ≤ p) :
    hits (stripe w p) 0 p = w := by
  have eq : hits (stripe w p) 0 p = ∑ i ∈ range p, if i < w then 1 else 0 := by
    apply sum_congr rfl
    intro i hi
    simp [bit,stripe,Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq, ← sum_filter]
  have he : (range p).filter (fun i => i < w) = range w := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [he]

theorem stripe_many (w p : ℕ) (hw : w ≤ p) (k : ℕ) :
    hits (stripe w p) 0 (p*k) = w*k := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (p*k),hits_add,stripe_block w p hw, Nat.zero_add]
    have h : hits (stripe w p) p (p*k) = hits (stripe w p) 0 (p*k) := by
      simp only [hits, Nat.zero_add, stripe_period]
    rw [h,ih,Nat.mul_succ, Nat.add_comm]

theorem stripe_half {w : ℕ} (hw : 0 < w) : UpperHalf (stripe w (2*w)) := by
  intro q N
  refine ⟨0,(2*w)*N, Nat.le_mul_of_pos_left N (by omega), ?_⟩
  rw [stripe_many _ _ (by omega)]
  nlinarith

theorem stripe_miss {w p d : ℕ} (h₁ : w ≤ d % p) (h₂ : d % p + w ≤ p) (_hp : 0 < p) :
    (d : ℤ) ∉ D_A (stripe w p) := by
  intro h
  have hi : Set.Infinite {x : ℕ × ℕ | x.1 ∈ stripe w p ∧ x.2 ∈ stripe w p ∧
      (x.1 : ℤ)-x.2 = d} := h
  obtain ⟨⟨a,b⟩,ha,hb,hd⟩ := hi.nonempty
  change a % p < w at ha
  change b % p < w at hb
  dsimp only at hd
  have he : a = b+d := by omega
  rw [he,Nat.add_mod,Nat.mod_eq_of_lt (show b%p + d%p < p by omega)] at ha
  omega

def stripes (i : ℕ) := stripe (2^i) (2*(2^i))

theorem stripe_dvd (t n : ℕ) (h : ∀ i < t, (n : ℤ) ∈ D_A (stripes i)) :
    2^t ∣ n := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨r,hr⟩ := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    by_cases he : Even r
    · obtain ⟨b,hb⟩ := he
      exact ⟨b,by rw [hr,hb,pow_succ];ring⟩
    · have hr' : r = 2*(r/2)+1 := by
        by_contra hn
        exact he ⟨r/2,by omega⟩
      have hp : 0 < 2^t := by positivity
      have hm : n % (2*(2^t)) = 2^t := by
        have hh : n = 2^t + (2*(2^t))*(r/2) := by
          calc
            n = 2^t * (2*(r/2)+1) := by rw [← hr',hr]
            _ = _ := by ring
        rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      exact False.elim (stripe_miss (w := 2^t) (p := 2*(2^t)) (d := n)
        (by omega) (by omega) (by omega) ht)

theorem sharp (t : ℕ) :
    let S := {d : ℤ | ∀ i < t, d ∈ D_A (stripes i)}
    (∀ i < t, UpperHalf (stripes i)) ∧ GapAtMost S (2^t) ∧
      ∀ M : ℕ, M < 2^t → ¬ GapAtMost S M := by
  dsimp only
  refine ⟨fun i _ => stripe_half (by positivity),?_,?_⟩
  · have h := half_joint stripes (range t) (fun i _ => (stripe_half (w := 2^i) (by positivity)).half)
    simpa only [mem_range, card_range] using h
  · intro M hM hm
    obtain ⟨z,hz,h₁,h₂⟩ := hm 1
    have hd : 2^t ∣ z.toNat := stripe_dvd t z.toNat (by
      intro i hi
      rw [Int.toNat_of_nonneg (by omega)]
      exact hz i hi)
    have := Nat.le_of_dvd (show 0 < z.toNat by omega) hd
    omega

theorem one_third (M : ℕ) :
    ∃ A : Set ℕ, (∀ N : ℕ, ∃ n ≥ N, 3 * hits A 0 n = n) ∧ ¬ GapAtMost (D_A A) M := by
  let w := M+1
  refine ⟨stripe w (3*w),?_,?_⟩
  · intro N
    refine ⟨3*w*N,Nat.le_mul_of_pos_left _ (by unfold w;omega),?_⟩
    rw [stripe_many _ _ (by omega), mul_assoc]
  · intro hb
    obtain ⟨d,hd,hl,hu⟩ := hb w
    have he : d.toNat % (3*w) = d.toNat := Nat.mod_eq_of_lt (by unfold w at *;omega)
    have hmiss := stripe_miss (d := d.toNat) (w := w) (p := 3*w)
      (by omega) (by unfold w at *;omega) (by unfold w;omega)
    rw [Int.toNat_of_nonneg (by omega)] at hmiss
    exact hmiss hd

end Waves332

open Finset Filter Topology
namespace Waves332

open Classical in
def positiveDiff (A : Set ℕ) : Set ℕ := {d | (d : ℤ) ∈ D_A A}

def Profile (h : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ hits A u n

def Sizes (h : ℕ → ℕ) : Prop := ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n

def ratios (h : ℕ → ℕ) (j : ℕ) : Set ℝ :=
  (fun n : ℕ => (h n : ℝ) / n) '' Set.Ici (2^j)

def rho (h : ℕ → ℕ) (j : ℕ) : ℝ := sSup (ratios h j)

def harmonic (S : Set ℕ) (d : ℕ) : ℝ := (bit S d : ℝ) / d

theorem harm_pos (S : Set ℕ) (d : ℕ) : 0 ≤ harmonic S d := by
  unfold harmonic; positivity

theorem ratios_ne (h : ℕ → ℕ) (j : ℕ) : (ratios h j).Nonempty :=
  ⟨_,2^j,Set.mem_Ici.mpr le_rfl,rfl⟩

theorem ratio_le {h : ℕ → ℕ} (hh : Sizes h) {j n : ℕ} (hn : 2^j ≤ n) :
    (h n : ℝ) / n ≤ rho h j := by
  have hb : BddAbove (ratios h j) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    have hp := lt_of_lt_of_le (show 0 < 2^j by positivity) (show 2^j ≤ a from ha)
    rw [div_le_iff₀ (by positivity : 0 < (a:ℝ)),one_mul]
    exact_mod_cast (hh a hp).2
  exact le_csSup hb ⟨n,hn,rfl⟩

theorem rho_pos {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) : 0 ≤ rho h j :=
  le_trans (by positivity) (ratio_le hh (j:=j) le_rfl)

theorem partial_summable {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) {C : ℝ}
    (hb : ∀ n : ℕ, ∑ i ∈ range (2^n), f i ≤ C) : Summable f := by
  apply summable_of_sum_le (show 0 ≤ f from hp) (c:=C)
  intro F
  let n := (F.sup id).log2 + 1
  have hsub : F ⊆ range (2^n) := by
    intro i hi
    have h : i ≤ F.sup id := le_sup (f:=id) hi
    exact mem_range.mpr (h.trans_lt Nat.lt_log2_self)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp i)).trans (hb n)

def mass (S : Set ℕ) (j : ℕ) : ℝ := (hits S 0 (2^j) : ℝ) / 2^j
def partialH (S : Set ℕ) (j : ℕ) : ℝ := ∑ i ∈ range (2^j), harmonic S i

theorem mass_pos (S : Set ℕ) (j : ℕ) : 0 ≤ mass S j := by unfold mass; positivity

theorem splitH (S : Set ℕ) (j : ℕ) : partialH S (j+1) =
    partialH S j + ∑ i ∈ range (2^j), harmonic S (2^j+i) := by
  unfold partialH
  rw [pow_succ,mul_two,sum_range_add]

theorem mass_step (S : Set ℕ) (j : ℕ) :
    2 * mass S (j+1) ≤ mass S j + 2*(partialH S (j+1)-partialH S j) := by
  rw [splitH,add_sub_cancel_left]
  have key : (hits S (2^j) (2^j) : ℝ) / 2^j ≤
      2 * ∑ i ∈ range (2^j), harmonic S (2^j+i) := by
    unfold hits
    rw [Nat.cast_sum,Finset.sum_div, Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hl : i < 2^j := mem_range.mp hi
    have hr : (i:ℝ) < 2^j := by exact_mod_cast hl
    unfold harmonic
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ)^j+i ≤ 2*2^j by linarith)
       (show (0:ℝ) ≤ bit S (2^j+i) by positivity)
    nlinarith only [h]
  unfold mass
  rw [pow_succ (2:ℕ),mul_two,hits_add,Nat.zero_add,Nat.cast_add,pow_succ (2:ℝ)]
  calc
    _ = (hits S 0 (2^j) : ℝ)/2^j + (hits S (2^j) (2^j) : ℝ)/2^j := by ring
    _ ≤ _ := add_le_add le_rfl key

theorem summable_mass {S : Set ℕ} (hh : Summable (harmonic S)) : Summable (mass S) := by
  have est (J : ℕ) : ∑ j ∈ range J, mass S j + 2*mass S J ≤
      2*mass S 0 + 2*partialH S J := by
    induction J with
    | zero => simp [partialH, harmonic]
    | succ j ih =>
      rw [sum_range_succ]
      linarith only [ih,mass_step S j]
  apply partial_summable (mass_pos S) (C:=2 * mass S 0 + 2 * ∑' i, harmonic S i)
  intro n
  have ub' : partialH S (2^n) ≤ ∑' i, harmonic S i :=
    hh.sum_le_tsum _ (fun i _ => harm_pos S i)
  linarith only [ub',est (2^n), mass_pos S (2^n)]
end Waves332

open Finset Filter Topology
namespace Waves332

open Classical in
theorem hits_count (A : Set ℕ) (u n : ℕ) :
    hits A u n = ((range n).filter (fun i => u+i ∈ A)).card := by
  simp only [hits, bit, sum_boole, Nat.cast_id]

theorem tail_le (A : Set ℕ) (L : ℕ) :
    ∃ C, ∀ u ≥ C, hits A u L ≤ hits (positiveDiff A) 0 L := by
  classical
  have ev (d : ℕ) : ∃ C : ℕ, ∀ n ≥ C, n ∈ A → n+d ∈ A → (d : ℤ) ∈ D_A A := by
    by_cases hd : (d : ℤ) ∈ D_A A
    · exact ⟨0,fun _ _ _ _ => hd⟩
    obtain ⟨c,hc⟩ := avoid hd
    refine ⟨c,?_⟩
    intro n hn h₁ h₂
    have := hc n hn
    simp [bit,h₁,h₂] at this
  choose c hc using ev
  refine ⟨(range L).sup c, ?_⟩
  intro u hu
  rw [hits_count,hits_count]
  let F := (range L).filter (fun i => u+i ∈ A)
  change F.card ≤ _
  by_cases hF : F.Nonempty
  · let a := F.min' hF
    have ha : u + a ∈ A := (mem_filter.mp (min'_mem F hF)).2
    have hm (i : ℕ) (hi : i ∈ F) : a ≤ i := min'_le F i hi
    apply card_le_card_of_injOn (fun i => i-a)
    · intro i hi
      have hi' := (mem_filter.mp (show i ∈ F from hi))
      have hil := mem_range.mp hi'.1
      have hia := hm i hi
      have hd := mem_range.mpr (show i-a < L by omega)
      have hle : c (i-a) ≤ u := (le_sup (f:=c) hd).trans hu
      refine mem_filter.mpr ⟨hd,?_⟩
      rw [Nat.zero_add]
      exact hc (i-a) (u+a) (by omega) ha (by rw [show u+a+(i-a) = u+i by omega];exact hi'.2)
    · intro i hi j hj he
      have := hm i hi
      have := hm j hj
      dsimp at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp hF]

theorem tail_tile {A : Set ℕ} {L C H : ℕ} (hL : 0 < L)
    (h : ∀ u ≥ C, hits A u L ≤ H) (n : ℕ) :
    ∀ u ≥ C, L*hits A u n ≤ H*(n+L) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases hn : n ≤ L
    · have hm : hits A u n ≤ H := by
        apply le_trans _ (h u hu)
        rw [show L = n+(L-n) by omega,hits_add]
        omega
      exact (Nat.mul_le_mul_left L hm).trans (by nlinarith)
    · let p := n-L
      have hr := ih p (by unfold p; omega) u hu
      have hm := Nat.mul_le_mul_left L (h (u+p) (by omega))
      rw [show n = p+L by unfold p;omega, hits_add]
      nlinarith only [hr,hm]

theorem rho_mass {h : ℕ → ℕ} {A : Set ℕ} (hA : Profile h A) (j : ℕ) :
    rho h j ≤ 2 * mass (positiveDiff A) j := by
  obtain ⟨C,hC⟩ := tail_le A (2^j)
  apply csSup_le (ratios_ne h j)
  rintro _ ⟨n,hn,rfl⟩
  change 2^j ≤ n at hn
  have hp : 0 < n := (show 0 < 2^j by positivity).trans_le hn
  obtain ⟨u,hu,hh⟩ := hA n hp C
  have hm := (Nat.mul_le_mul_left (2^j) hh).trans (tail_tile (by positivity) hC n u hu)
  have hb := hm.trans (Nat.mul_le_mul_left _ (show n+2^j ≤ n+n by omega))
  unfold mass
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hf : (2:ℝ)^j * h n ≤ (hits (positiveDiff A) 0 (2^j) : ℝ) * (n+n : ℝ) := by
    exact_mod_cast hb
  nlinarith only [hf]

theorem forced_divergence {h : ℕ → ℕ} (hh : Sizes h) (hr : ¬ Summable (rho h))
    (A : Set ℕ) (hA : Profile h A) : ¬ Summable (harmonic (positiveDiff A)) := by
  intro hs
  apply hr
  have ht := summable_mass hs
  apply summable_of_sum_le (show 0 ≤ rho h from rho_pos hh)
    (c := 2 * ∑' j, mass (positiveDiff A) j)
  intro F
  apply (sum_le_sum (s := F) (fun i _ => rho_mass hA i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => mass_pos _ i)) (by norm_num)

end Waves332

open Finset Filter Topology
namespace Waves332

def lev (h : ℕ → ℕ) (n : ℕ) : ℕ := (n / h n).log2
def stepSize (h : ℕ → ℕ) (n : ℕ) : ℕ := 2 ^ lev h n

theorem step_pos (h : ℕ → ℕ) (n : ℕ) : 0 < stepSize h n := by
  unfold stepSize; positivity

theorem step_fits {h : ℕ → ℕ} (hh : Sizes h) {n : ℕ} (hn : 0 < n) :
    stepSize h n * h n ≤ n := by
  have hpos := Nat.div_pos (hh n hn).2 (hh n hn).1
  exact (Nat.mul_le_mul_right _ (Nat.log2_self_le hpos.ne')).trans (Nat.div_mul_le_self _ _)

theorem step_ratio {h : ℕ → ℕ} (hh : Sizes h) {j n : ℕ} (hn : 2^j ≤ n) :
    1 / (stepSize h n : ℝ) ≤ 2 * rho h j := by
  have hpos : 0 < n := (show 0 < 2^j by positivity).trans_le hn
  have hn' : n / h n < stepSize h n * 2 := by
    simpa only [stepSize,lev,pow_succ] using (Nat.lt_log2_self (n := n / h n))
  have hx := (Nat.div_lt_iff_lt_mul (hh n hpos).1).mp hn'
  have hy : (n : ℝ) < stepSize h n * 2 * (h n:ℝ) := by exact_mod_cast hx
  have hp := step_pos h n
  apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_le hh hn) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hy]

def widthAt (t : ℕ) : ℕ := t.unpair.1 + 1
def offset : ℕ → ℕ
  | 0 => 0
  | t+1 => offset t + widthAt t + t + 1

theorem offset_mono : StrictMono offset :=
  strictMono_nat_of_lt_succ (fun t => by rw [offset];omega)

theorem offset_ge (t : ℕ) : t ≤ offset t := by
  induction t with
  | zero => omega
  | succ t ih => rw [offset];omega

def sparse (h : ℕ → ℕ) : Set ℕ :=
  {x | ∃ t i : ℕ, i < h (widthAt t) ∧ x = offset t + stepSize h (widthAt t) * i}

theorem sparse_profile {h : ℕ → ℕ} (hh : Sizes h) : Profile h (sparse h) := by
  classical
  intro n hn C
  let t := Nat.pair (n-1) C
  have hw : widthAt t = n := by simp [widthAt,t];omega
  refine ⟨offset t,(Nat.right_le_pair (n-1) C).trans (offset_ge t),?_⟩
  rw [hits_count]
  have hp := step_pos h n
  conv_lhs => rw [← card_range (h n)]
  apply card_le_card_of_injOn (fun i => stepSize h n * i)
  · intro i hi
    have hlt := mem_range.mp (show i ∈ range (h n) from hi)
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left hlt hp).trans_le
      (step_fits hh hn)),?_⟩
    exact ⟨t,i,by rw [hw];exact hlt,by rw [hw]⟩
  · exact (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he)

theorem sparse_rep {h : ℕ → ℕ} (hh : Sizes h) {x : ℕ} (hx : x ∈ sparse h) :
    ∃ t : ℕ, offset t ≤ x ∧ x ≤ offset t + widthAt t ∧ stepSize h (widthAt t) ∣ x - offset t := by
  obtain ⟨t,i,hi,rfl⟩ := hx
  refine ⟨t,by omega,?_,by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _⟩
  have hl := (Nat.mul_le_mul_left _ hi.le).trans (step_fits hh (show 0 < widthAt t by unfold widthAt;omega))
  omega

theorem sparse_witness {h : ℕ → ℕ} (hh : Sizes h) {d : ℕ}
    (hd : d ∈ positiveDiff (sparse h)) (hpos : 0 < d) :
    ∃ n ≥ d, stepSize h n ∣ d := by
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ :=
    far_pair (d := (d:ℤ)) (A := sparse h) hd (offset (d+1))
  obtain ⟨t,ht,hT,hdiv⟩ := sparse_rep hh ha
  obtain ⟨u,hu,hU,hdiv'⟩ := sparse_rep hh hb
  have hu' : d < u := by
    by_contra! hh'
    have hl := offset_mono.monotone (Nat.succ_le_succ hh')
    change offset u + widthAt u + u + 1 ≤ offset (d+1) at hl
    omega
  have same : t = u := by
    rcases lt_trichotomy t u with htu|htu|htu
    · have hl := offset_mono.monotone (Nat.succ_le_of_lt htu)
      rw [offset] at hl
      omega
    · exact htu
    · have hl := offset_mono.monotone (Nat.succ_le_of_lt htu)
      rw [offset] at hl
      omega
  subst u
  refine ⟨widthAt t,by omega,?_⟩
  have hdv := Nat.dvd_sub hdiv hdiv'
  rwa [show a - offset t - (b-offset t) = d by omega] at hdv
end Waves332

open Finset Filter Topology
namespace Waves332

theorem tail_divisor {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) :
    ∃ q : ℕ, 0 < q ∧ 1 / (q : ℝ) ≤ 2 * rho h j ∧
      ∀ d ∈ positiveDiff (sparse h), 2^j ≤ d → q ∣ d := by
  classical
  let P (a : ℕ) := ∃ n ≥ 2^j, lev h n = a
  have hex : ∃ a, P a := ⟨_, 2^j, le_rfl, rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.find_spec hex
  refine ⟨stepSize h n,step_pos h n,step_ratio hh hn,?_⟩
  intro d hd hl
  obtain ⟨k,hk,hdiv⟩ := sparse_witness hh hd (lt_of_lt_of_le (by positivity) hl)
  apply dvd_trans _ hdiv
  apply Nat.pow_dvd_pow
  rw [he]
  exact Nat.find_min' hex ⟨k,hl.trans hk,rfl⟩

theorem sparse_slice {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) :
    (∑ i ∈ range (2^j), harmonic (positiveDiff (sparse h)) (2^j+i)) ≤ 4 * rho h j := by
  classical
  let S := positiveDiff (sparse h)
  let L : ℕ := 2^j
  let F := (range L).filter (fun i => L+i ∈ S)
  have hl : 0 < L := by unfold L;positivity
  obtain ⟨q,hq,he,hd⟩ := tail_divisor hh j
  have fd (i : ℕ) (hi : i ∈ F) : q ∣ L+i :=
    hd _ (mem_filter.mp hi).2 (Nat.le_add_right _ _)
  have hcount : F.card ≤ (2*L)/q := by
    conv_rhs => rw [← card_range (2*L/q)]
    apply card_le_card_of_injOn (fun i => (L+i)/q - 1)
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp (show i ∈ F from hi)).1
      have hle := Nat.div_le_div_right (c:=q) (show L+i ≤ 2*L by omega)
      have hp := Nat.div_pos (Nat.le_of_dvd (show 0 < L+i by omega) (fd i hi)) hq
      exact mem_range.mpr (by dsimp;omega)
    · intro i hi k hk hik
      have h₁ := Nat.div_pos (Nat.le_of_dvd (show 0 < L+i by omega) (fd i hi)) hq
      have h₂ := Nat.div_pos (Nat.le_of_dvd (show 0 < L+k by omega) (fd k hk)) hq
      dsimp at hik
      have hh' : (L+i)/q = (L+k)/q := by omega
      have hmul := congrArg (fun a => q*a) hh'
      rw [Nat.mul_div_cancel' (fd _ hi),Nat.mul_div_cancel' (fd _ hk)] at hmul
      omega
  have hcard : (F.card : ℝ) * q ≤ 2 * (L : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right q hcount).trans (Nat.div_mul_le_self (2*L) q)
  have hsum : (∑ i ∈ range L, harmonic S (L+i)) ≤ (F.card:ℝ)/L := by
    calc
      _ ≤ ∑ i ∈ range L, (bit S (L+i):ℝ)/L := by
        apply sum_le_sum
        intro i _
        unfold harmonic
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.le_add_right L i)
      _ = _ := by
        rw [← sum_div, ← Nat.cast_sum]
        have eq : ∑ i ∈ range L, bit S (L+i) = F.card := hits_count S L L
        rw [eq]
  apply hsum.trans
  have hmid : (F.card:ℝ)/L ≤ 2 * (1/(q:ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hcard
  linarith only [hmid,he]

theorem sparse_sum {h : ℕ → ℕ} (hh : Sizes h) (hs : Summable (rho h)) :
    Summable (harmonic (positiveDiff (sparse h))) := by
  have est (N : ℕ) : partialH (positiveDiff (sparse h)) N ≤ 4 * ∑ j ∈ range N, rho h j := by
    induction N with
    | zero => simp [partialH,harmonic]
    | succ N ih =>
      rw [splitH,sum_range_succ]
      linarith only [ih,sparse_slice hh N]
  apply partial_summable (harm_pos _) (C:=4 * ∑' j, rho h j)
  intro n
  exact (est n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun j _ => rho_pos hh j)) (by norm_num))

/-- 任意指定的整数局部计数下界，强制所有集合的重复正差值倒数和发散的充要条件。 -/
theorem reciprocal_criterion (h : ℕ → ℕ) (hh : Sizes h) :
    (∀ A : Set ℕ, Profile h A → ¬ Summable (harmonic (positiveDiff A))) ↔
    ¬ Summable (rho h) := by
  constructor
  · intro hall hs
    exact hall (sparse h) (sparse_profile hh) (sparse_sum hh hs)
  · exact forced_divergence hh

end Waves332

open Finset Filter Topology
namespace Waves332

def realRho (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))

def rounded (h : ℕ → ℝ) (n : ℕ) : ℕ := ⌈h n⌉₊

def RealSizes (h : ℕ → ℝ) := ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n

theorem size_ceil {h : ℕ → ℝ} (hh : RealSizes h) : Sizes (rounded h) := by
  intro n hn
  have hb := hh n hn
  unfold rounded
  exact ⟨Nat.ceil_pos.mpr (by linarith [hb.1]), Nat.ceil_le.mpr hb.2⟩

theorem real_compare {h : ℕ → ℝ} (hh : RealSizes h) (j : ℕ) :
    0 ≤ realRho h j ∧ realRho h j ≤ rho (rounded h) j ∧
    rho (rounded h) j ≤ 2 * realRho h j := by
  have H := size_ceil hh
  let S := (fun n : ℕ => h n / n) '' Set.Ici (2^j)
  have ub : ∀ x ∈ S, x ≤ rho (rounded h) j := by
    rintro _ ⟨n,hn,rfl⟩
    exact le_trans (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)) (ratio_le H hn)
  have hp : 0 < (2 : ℕ)^j := by positivity
  have ne : S.Nonempty := ⟨_,2^j,Set.mem_Ici.mpr le_rfl,rfl⟩
  have bdd : BddAbove S := ⟨_,ub⟩
  refine ⟨?_,csSup_le ne ub,csSup_le (ratios_ne _ _) ?_⟩
  · have hl : 0 ≤ h (2^j) := le_trans zero_le_one (hh _ hp).1
    exact le_trans (div_nonneg hl (by positivity : 0 ≤ ((2^j : ℕ):ℝ)))
      (le_csSup bdd ⟨2^j,Set.mem_Ici.mpr le_rfl,rfl⟩)
  · rintro _ ⟨n,hn,rfl⟩
    have hpos := hp.trans_le (show 2^j ≤ n from hn)
    have hl := (hh n hpos).1
    have hceil : (rounded h n : ℝ) ≤ 2 * h n := by
      unfold rounded
      linarith [Nat.ceil_lt_add_one (show 0 ≤ h n by linarith)]
    have hs : h n / n ≤ realRho h j := le_csSup bdd ⟨n,hn,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hceil (by positivity)

theorem sum_comparison {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hc : ∀ j, f j ≤ 2 * g j) (hs : Summable g) : Summable f := by
  apply summable_of_sum_le (show 0 ≤ f from hf) (c:=2 * ∑' j, g j)
  intro F
  apply (sum_le_sum (s:=F) (fun i _ => hc i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hg i)) (by norm_num)

open Classical in
theorem reciprocal_exact (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    (∀ A : Set ℕ, (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n : ℝ)) →
      ¬ Summable (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0)) ↔
    ¬ Summable (fun j : ℕ => sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))) := by
  have hc := real_compare (h:=h) hh
  have hs : Summable (rho (rounded h)) ↔ Summable (realRho h) := by
    have p := rho_pos (size_ceil (h:=h) hh)
    have q := fun j => (hc j).1
    exact ⟨sum_comparison q p (fun j => by linarith [(hc j).2.1,p j]),
      sum_comparison p q (fun j => (hc j).2.2)⟩
  have he (A : Set ℕ) :
      (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0) = harmonic (positiveDiff A) := by
    funext d
    by_cases hz : (d:ℤ) ∈ D_A A <;> simp [harmonic,bit,positiveDiff,hz]
  have he' (A : Set ℕ) :
      (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n : ℝ)) ↔ Profile (rounded h) A := by
    simp only [Profile, rounded, Nat.ceil_le]
  simp_rw [he, he']
  exact (reciprocal_criterion _ (size_ceil hh)).trans (not_congr hs)

end Waves332

open Finset Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

theorem χadd (n : ℤ) (x y : T) : χ n (x+y) = χ n x * χ n y := by
  simp only [χ,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem χneg (n : ℤ) (x : T) : χ n (-x) = χ (-n) x := by
  simp only [χ,fourier_apply,smul_neg,neg_smul]

theorem χsub (n : ℤ) (x y : T) : χ n (x-y) = χ n x * χ (-n) y := by
  rw [sub_eq_add_neg,χadd,χneg]

theorem χnorm (n : ℤ) (x : T) : ‖χ n x‖ = 1 := Circle.norm_coe _

theorem χone_eq {x : T} (h : χ 1 x = 1) : x = 0 := by
  apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
  apply Subtype.ext
  simpa only [χ,fourier_one, AddCircle.toCircle_zero, Circle.coe_one] using h

def shape (x : T) : ℂ := (1 + χ 1 x) / 2

theorem shape_lt {x : T} (h : x ≠ 0) : ‖shape x‖ < 1 := by
  have he : (1:ℂ) - χ 1 x ≠ 0 := sub_ne_zero.mpr (fun e => h (χone_eq e.symm))
  have hp := sq_pos_of_pos (norm_pos_iff.mpr he)
  have H := parallelogram_law_with_norm ℂ (1:ℂ) (χ 1 x)
  rw [norm_one,χnorm] at H
  unfold shape
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  nlinarith

theorem shrink {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ x : T, r ≤ ‖x‖ → ‖shape x‖ ≤ a := by
  let s : Set T := {x | r ≤ ‖x‖}
  have hc : IsCompact s := (isClosed_le continuous_const continuous_norm).isCompact
  by_cases h : s.Nonempty
  · have hs : Continuous shape := (continuous_const.add (χ 1).continuous).div_const _
    obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn h hs.norm.continuousOn
    have h0 : x ≠ 0 := by
      intro he
      have hh : r ≤ ‖x‖ := hx
      rw [he,norm_zero] at hh
      linarith
    exact ⟨_,norm_nonneg _,shape_lt h0,fun _ ht => hm ht⟩
  · exact ⟨0,le_rfl,zero_lt_one, fun x hx => False.elim (h ⟨x,hx⟩)⟩

def carrier (d : ℤ) (x : T) : Cx := χ d x • χ (-d)
def beam (x : T) : Cx := (2:ℂ)⁻¹ • (carrier 0 x + carrier 1 x)
def scan (z : ℤ) (N : ℕ) (x : T) : Cx := ∑ i ∈ range N, carrier (z+i) x
def probe (z : ℤ) (N p : ℕ) (x : T) : Cx := (beam x)^p * scan z N x

theorem carrier_eval (d : ℤ) (x y : T) : carrier d x y = χ d (x-y) := by
  rw [χsub]
  rfl

theorem beam_eval (x y : T) : beam x y = shape (x-y) := by
  simp only [beam,ContinuousMap.smul_apply,ContinuousMap.add_apply,carrier_eval,shape,
    smul_eq_mul,show χ 0 (x-y) = 1 from fourier_zero,div_eq_mul_inv,mul_comm]

theorem cmul (d e : ℤ) (x : T) : carrier d x * carrier e x = carrier (d+e) x := by
  ext y
  rw [ContinuousMap.mul_apply,carrier_eval,carrier_eval,carrier_eval]
  exact fourier_add.symm

theorem cscan (z : ℤ) (N : ℕ) (x : T) (d : ℤ) :
    carrier d x * scan z N x = scan (d+z) N x := by
  simp only [scan, Finset.mul_sum, cmul,add_assoc]

theorem probe_succ (z : ℤ) (N p : ℕ) (x : T) :
    probe z N (p+1) x = (2:ℂ)⁻¹ • (probe z N p x + probe (z+1) N p x) := by
  unfold probe
  rw [pow_succ, mul_assoc]
  have hs : beam x * scan z N x = (2:ℂ)⁻¹ • (scan z N x + scan (z+1) N x) := by
    rw [beam,smul_mul_assoc,add_mul,cscan,cscan,zero_add,add_comm 1 z]
  rw [hs,mul_smul_comm,mul_add]

theorem probe_bound {r a : ℝ} (ha : ∀ x : T, r ≤ ‖x‖ → ‖shape x‖ ≤ a)
    (z : ℤ) (N p : ℕ) (x y : T) (h : r ≤ dist x y) :
    ‖probe z N p x y‖ ≤ a^p * N := by
  rw [dist_eq_norm] at h
  rw [probe,ContinuousMap.mul_apply,ContinuousMap.pow_apply,beam_eval,norm_mul,norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha _ h) p) ?_
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans (ha _ h)) _)
  rw [scan,ContinuousMap.sum_apply]
  apply (norm_sum_le _ _).trans
  simp only [carrier_eval,χnorm,sum_const,card_range,nsmul_eq_mul,mul_one,le_refl]
end Waves332

open Finset Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

theorem carrier_avg (d k : ℤ) (x : T) :
    avg m (carrier d x * χ k) = if d = k then χ k x else 0 := by
  have he : χ (-d) * χ k = χ (k-d) := by
    rw [shift_char,neg_sub]
  rw [carrier,smul_mul_assoc,he,map_smul,smul_eq_mul]
  have hh : avg m (χ (k-d)) = if k-d = 0 then 1 else 0 := m_char _
  rw [hh]
  by_cases h : d = k
  · subst d; simp
  · simp [sub_eq_zero,h,Ne.symm h]

theorem scan_avg {z k : ℤ} {N : ℕ} (lo : z ≤ k) (hi : k < z+N) (x : T) :
    avg m (scan z N x * χ k) = χ k x := by
  rw [scan,Finset.sum_mul,map_sum]
  rw [sum_eq_single_of_mem (k-z).toNat (mem_range.mpr (by omega))]
  · rw [carrier_avg,show z+((k-z).toNat:ℤ)=k by omega]
    simp
  · intro i _ h
    rw [carrier_avg]
    simp [show z + (i:ℤ) ≠ k by omega]

theorem probe_avg {z k : ℤ} {N p : ℕ} (lo : z+p ≤ k) (hi : k < z+N) (x : T) :
    avg m (probe z N p x * χ k) = χ k x := by
  induction p generalizing z with
  | zero => rw [probe,pow_zero,one_mul]; exact scan_avg (by omega) hi _
  | succ p ih =>
    rw [probe_succ,smul_mul_assoc,add_mul,map_smul,map_add,smul_eq_mul,
      ih (z:=z) (by omega) hi,ih (z:=z+1) (by omega) (by omega)]
    ring

theorem kill_probe {J : Type} [Fintype J] (x : J → T) (w : J → ℂ)
    (L : Cx →ₗ[ℂ] ℂ) (z : ℤ) (N p : ℕ)
    (h : ∀ d : ℤ, z ≤ d → d < z+N+p → (∑ i, w i * χ d (x i)) * L (χ (-d)) = 0) :
    ∑ i, w i * L (probe z N p (x i)) = 0 := by
  induction p generalizing z with
  | zero =>
    simp only [probe,pow_zero,one_mul,scan,map_sum,Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t ht
    have ht' := mem_range.mp ht
    have he := h (z+t) (by omega) (by omega)
    rw [Finset.sum_mul] at he
    simpa only [carrier,map_smul,smul_eq_mul,mul_assoc] using he
  | succ p ih =>
    have h₁ := ih z (fun d hl hu => h d hl (by omega))
    have h₂ := ih (z+1) (fun d hl hu => h d (by omega) (by omega))
    simp only [probe_succ,map_smul,map_add,smul_eq_mul]
    simp_rw [show ∀ a b c : ℂ, a * (2⁻¹ * (b + c)) = 2⁻¹ * (a*b + a*c) from
      fun a b c => by ring]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,h₁,h₂,add_zero,mul_zero]

theorem window_est {μ ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : ℤ} {η : ℝ} (hp : 0 < η) {c : T} {r t : ℝ} (ht : t < r)
    (h : ∀ f : Cx, (∀ y, y ∉ ball c r → f y = 0) →
        delta μ ν f = (η : ℂ) * avg m (f * χ k))
    {B : ℝ} (hB : 0 ≤ B) (f : Cx) (hf : ∀ y : T, t ≤ dist y c → ‖f y‖ ≤ B) :
    ‖delta μ ν f - η * avg m (f * χ k)‖ ≤ (4+η)*B := by
  have hd : Disjoint (ball c r)ᶜ (closedBall c t) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    exact hy (mem_ball.mpr ((mem_closedBall.mp hy').trans_lt ht))
  obtain ⟨g,hg0,hg1,hg⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_ball.isClosed_compl isClosed_closedBall hd
  let b : Cx := ⟨fun y => (g y : ℂ),Complex.continuous_ofReal.comp g.continuous⟩
  have hb : ‖f - b*f‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).2
    intro y
    rw [ContinuousMap.sub_apply,ContinuousMap.mul_apply, ← one_sub_mul,norm_mul]
    change ‖1-(g y:ℂ)‖ * ‖f y‖ ≤ B
    by_cases hy : y ∈ closedBall c t
    · have h1 : g y = 1 := hg1 hy
      simpa [h1] using hB
    · have hle : ‖1-(g y:ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hg y).2)]
        linarith [(hg y).1]
      simpa only [one_mul] using mul_le_mul hle (hf y (le_of_not_ge (fun hc =>
        hy (mem_closedBall.mpr hc)))) (norm_nonneg _) zero_le_one
  have he := h (b*f) (by
    intro y hy
    have hb0 : g y = 0 := hg0 hy
    show (g y:ℂ) * f y = 0
    simp [hb0])
  let a := f - b*f
  have hh : delta μ ν f - η * avg m (f * χ k) =
      delta μ ν a - η * avg m (a * χ k) := by
    dsimp only [a]
    rw [map_sub,sub_mul,map_sub,he]
    ring
  rw [hh]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp,add_mul]
  apply add_le_add ((delta_le _ _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply (avg_le _ _).trans
  apply (norm_mul_le _ _).trans
  rwa [show ‖χ k‖ = 1 from fourier_norm _,mul_one]

end Waves332

open Finset Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

def sites (c : T) (r : ℝ) (N : ℕ) (i : ℕ) : T := c + (((i : ℝ)/N - r/2 : ℝ) : T)

theorem sites_close {N M : ℕ} {r : ℝ} (hp : 0 < N) (hu : r ≤ 1)
    (hm : (M:ℝ) ≤ r*N) (c : T) (i : Fin M) :
    dist (sites c r N i) c ≤ r/2 := by
  have h₁ : (i.val:ℝ)/N < r := (div_lt_iff₀ (by positivity)).mpr
    ((show (i.val:ℝ) < M by exact_mod_cast i.isLt).trans_le hm)
  have h₂ : 0 ≤ (i.val:ℝ)/N := by positivity
  have hb : |(i.val:ℝ)/N - r/2| ≤ r/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [sites,dist_eq_norm,add_sub_cancel_left]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; linarith)]
  exact hb

theorem sites_inj {N M : ℕ} {r : ℝ} (hp : 0 < N) (hm : M ≤ N)
    (c : T) {i j : Fin M} (he : sites c r N i = sites c r N j) : i = j := by
  have hi (t : Fin M) : (t.val:ℝ)/N - r/2 ∈ Set.Ico (-(r/2)) (-(r/2)+1) := by
    have h : (t.val:ℝ)/N < 1 := (div_lt_one (by positivity)).mpr
      (by exact_mod_cast t.isLt.trans_le hm)
    have h' : 0 ≤ (t.val:ℝ)/N := by positivity
    exact ⟨by linarith,by linarith⟩
  have hh := AddCircle.injOn_coe_Ico (1:ℝ) (-(r/2)) (hi i) (hi j) (add_left_cancel he)
  have hq := (div_left_inj₀ (show (N:ℝ) ≠ 0 by positivity)).mp (sub_left_inj.mp hh)
  exact Fin.ext (by exact_mod_cast hq)

theorem sites_period {N : ℕ} (hp : 0 < N) (r : ℝ) (c : T) (i j : ℕ) :
    N • (sites c r N i - sites c r N j) = 0 := by
  rw [sites,sites,add_sub_add_left_eq_sub,← AddCircle.coe_sub,← AddCircle.coe_nsmul]
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  refine ⟨(i:ℤ)-j,?_⟩
  rw [zsmul_eq_mul,nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem finite_ortho {N M : ℕ} (hp : 0 < N) (hm : M ≤ N)
    (r : ℝ) (c : T) (z : ℤ) (i j : Fin M) :
    (∑ k ∈ range N, χ (z+k) (sites c r N i) * χ (-(z+k)) (sites c r N j)) =
    if i = j then (N:ℂ) else 0 := by
  simp_rw [← χsub]
  by_cases he : i = j
  · subst i
    simp [χ]
  let y := sites c r N i - sites c r N j
  have h1 : χ 1 y ≠ 1 := fun h => he (sites_inj hp hm c (sub_eq_zero.mp (χone_eq h)))
  have hv (n : ℕ) : χ (z+n) y = χ z y * (χ 1 y)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc, show χ (z+(n:ℤ)+1) y =
        χ (z+(n:ℤ)) y * χ 1 y from fourier_add,ih,pow_succ,mul_assoc]
  have h2 : (χ 1 y)^N = 1 := by
    simp only [χ,fourier_one,← Circle.coe_pow,← AddCircle.toCircle_nsmul,y,
      sites_period hp, AddCircle.toCircle_zero, Circle.coe_one]
  have hz : ∑ k ∈ range N, (χ 1 y)^k = 0 := by
    have heq := geom_sum_mul (χ 1 y) N
    rw [h2,sub_self] at heq
    exact (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr h1)
  change (∑ k ∈ range N, χ (z+k) y) = _
  simp_rw [hv]
  rw [← Finset.mul_sum,hz,mul_zero]
  simp [he]

theorem recover_bound {N M : ℕ} (hp : 0 < N) (hm : M ≤ N) (r : ℝ) (c : T) (z : ℤ)
    (w : Fin M → ℂ) (E : ℝ)
    (he : ∀ k ∈ range N, ‖∑ i, w i * χ (z+k) (sites c r N i)‖ ≤ E)
    (j : Fin M) : ‖w j‖ ≤ E := by
  have hid : (∑ k ∈ range N, (∑ i, w i * χ (z+k) (sites c r N i)) *
      χ (-(z+k)) (sites c r N j)) = w j * N := by
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,finite_ortho hp hm r c z]
    simp
  have hbound : ‖w j * (N:ℂ)‖ ≤ (N:ℝ)*E := by
    rw [← hid]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ range N, E := by
        apply sum_le_sum
        intro k hk
        rw [norm_mul,χnorm,mul_one]
        exact he k hk
      _ = _ := by simp
  rw [norm_mul,Complex.norm_natCast,mul_comm] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)
end Waves332

open Finset Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

theorem weight_est {J : Type} [Fintype J] (w v target : J → ℂ)
    (B : ℝ) (_hp : 0 ≤ B) (he : ∀ i, ‖v i - target i‖ ≤ B)
    (h0 : ∑ i, w i * v i = 0) :
    ‖∑ i, w i * target i‖ ≤ (∑ i, ‖w i‖) * B := by
  have heq : ∑ i, w i * target i = ∑ i, w i * (target i - v i) := by
    simp only [mul_sub,sum_sub_distrib,h0,sub_zero]
  rw [heq,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)

theorem finite_count {ι : Type*} (A : ι → Set ℕ) {c : T} {l η r a : ℝ}
    (hη : 0 < η) (hr : r < l) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (ha' : ∀ x : T, (l-r)/4 ≤ ‖x‖ → ‖shape x‖ ≤ a)
    (hw : ∀ k : ℤ, ∃ (μ ν : Measure T) (hm : IsProbabilityMeasure μ)
      (hn : IsProbabilityMeasure ν), (∀ i,Realized (A i) μ) ∧ (∀ i,Realized (A i) ν) ∧
      ∀ f : Cx, (∀ x, x ∉ ball c (l/2) → f x = 0) →
        @delta μ ν hm hn f = (η : ℂ) * avg m (f * χ k))
    {N M p : ℕ} (hp : 0 < N) (hm : M ≤ N) (hM : (M:ℝ) ≤ r*N)
    (hsmall : (M:ℝ)*((4+η)*(a^p * (N+p:ℕ))) < η) (z : ℤ) :
    M ≤ boxCount (⋂ i, D_A (A i)) z (N+p+p) := by
  classical
  let D := ⋂ i, D_A (A i)
  let S := (Ico z (z + ((N+p+p:ℕ):ℤ))).filter (· ∈ D)
  let x (i : Fin M) := sites c r N i
  let V (i : Fin M) (d : S) := χ d.val (x i)
  let B := (4+η) * (a^p * (N+p:ℕ))
  have hb : 0 ≤ B := by unfold B; positivity
  have hv : LinearIndependent ℂ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw0
    let W := ∑ i, ‖w i‖
    have hw' : 0 ≤ W := by unfold W; positivity
    have hh (j : ℕ) (hj : j ∈ range N) :
        ‖∑ i, w i * χ (z+p+j) (x i)‖ ≤ W * B / η := by
      have hj' := mem_range.mp hj
      let k : ℤ := z+p+j
      obtain ⟨μ,ν,hμ,hν,hu,hv,hmn⟩ := hw k
      let : IsProbabilityMeasure μ := hμ
      let : IsProbabilityMeasure ν := hν
      let L := delta μ ν
      have hkill : ∑ i, w i * L (probe z (N+p) p (x i)) = 0 := by
        apply kill_probe
        intro d hl hu'
        by_cases hd : d ∈ D
        · have hs : d ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by omega⟩, hd⟩
          have hz := congrFun hw0 (⟨d,hs⟩ : S)
          simp only [Finset.sum_apply,Pi.smul_apply, smul_eq_mul,V, Pi.zero_apply] at hz
          rw [hz,zero_mul]
        · simp only [D,Set.mem_iInter,not_forall] at hd
          obtain ⟨i,hi⟩ := hd
          have hz : L (χ (-d)) = 0 := delta_char (hu i) (hv i) hi
          rw [hz,mul_zero]
      have he (i : Fin M) : ‖L (probe z (N+p) p (x i)) - η * χ k (x i)‖ ≤ B := by
        have hbound (y : T) (hy : (r/2+(l-r)/4) ≤ dist y c) :
            ‖probe z (N+p) p (x i) y‖ ≤ a^p * (N+p:ℕ) := by
          apply probe_bound ha'
          have hg : dist (x i) c ≤ r/2 := sites_close hp hr1 hM c i
          linarith [dist_triangle_left y c (x i),dist_comm y (x i),dist_comm c (x i)]
        have hs := window_est hη (by linarith : r/2+(l-r)/4 < l/2) hmn
          (by positivity) _ hbound
        rw [probe_avg (k:=k) (by dsimp [k];omega) (by dsimp [k];omega)] at hs
        exact hs
      have hs := weight_est w (fun i => L (probe z (N+p) p (x i)))
        (fun i => η * χ k (x i)) B hb he hkill
      simp_rw [show ∀ i, w i * (η * χ k (x i)) = η * (w i * χ k (x i))
        from fun i => by ring] at hs
      rw [← Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη] at hs
      rw [le_div_iff₀ hη,mul_comm]
      exact hs
    have hle (i : Fin M) : ‖w i‖ ≤ W*B/η :=
      recover_bound hp hm r c (z+p) w _ hh i
    have hsum : W ≤ M * (W * B / η) := by
      apply (sum_le_sum (s:=univ) (fun i _ => hle i)).trans
      simp
    have hz : W = 0 := by
      by_contra H
      have ht := mul_lt_mul_of_pos_left hsmall (lt_of_le_of_ne hw' (Ne.symm H))
      rw [← mul_div_assoc, le_div_iff₀ hη] at hsum
      change W * ((M:ℝ)*B) < _ at ht
      nlinarith only [ht,hsum]
    intro i
    have hi := hle i
    simpa [hz] using hi
  have hd := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin,Module.finrank_pi,Fintype.card_coe] at hd
  exact hd
end Waves332

open Finset Filter Topology MeasureTheory Metric
open scoped ComplexConjugate
namespace Waves332

theorem density_nonneg (D : Set ℤ) : 0 ≤ lowerDensity D := by
  have hb : BddAbove {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)} := by
    refine ⟨1,?_⟩
    rintro b ⟨N,hN,hb⟩
    have h : boxCount D 0 N ≤ N := by
      classical
      unfold boxCount
      apply (card_filter_le _ _).trans
      simp
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
    rw [one_mul]
    exact (hb 0).trans (by exact_mod_cast h)
  exact le_csSup hb ⟨1,by decide,fun z => by simp⟩

theorem density_ge {D : Set ℤ} {b : ℝ} {N : ℕ} (hN : 0 < N)
    (h : ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)) : b ≤ lowerDensity D := by
  apply le_csSup _ (show b ∈ {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∀ z : ℤ, a * n ≤ (boxCount D z n : ℝ)}
    from ⟨N,hN,h⟩)
  refine ⟨1,?_⟩
  rintro a ⟨n,hn,ha⟩
  have h' : boxCount D 0 n ≤ n := by
    classical
    unfold boxCount
    apply (card_filter_le _ _).trans
    simp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
  rw [one_mul]
  exact (ha 0).trans (by exact_mod_cast h')

theorem params {η a b r : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hbr : b < r) (hr : r ≤ 1) :
    ∃ N M p : ℕ, 0 < N ∧ M ≤ N ∧ (M:ℝ) ≤ r*N ∧
      (M:ℝ)*((4+η)*(a^p * (N+p:ℕ))) < η ∧ b * (N+p+p:ℕ) ≤ M := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4 ha ha1).const_mul (2*(4+η))
  rw [mul_zero] at ht
  have h1 := ht.eventually (gt_mem_nhds hη)
  have h2 : ∀ᶠ p : ℕ in atTop, (2*b+1)/(r-b) < (p:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨p,hp,hp',hp1⟩ := (h1.and (h2.and (eventually_ge_atTop 1))).exists
  change 2*(4+η)*((p:ℝ)^4 * a^p) < η at hp
  have hpn : (1:ℝ) ≤ p := by exact_mod_cast hp1
  rw [div_lt_iff₀ (by linarith : 0 < r-b)] at hp'
  let M := ⌊r*(p:ℝ)^2⌋₊
  have hr0 := hb.trans hbr.le
  have hM : (M:ℝ) ≤ r*(p:ℝ)^2 := Nat.floor_le (by positivity)
  have hMN := hM.trans (mul_le_of_le_one_left (by positivity) hr)
  refine ⟨p^2,M,p,by positivity,by exact_mod_cast hMN,by simpa only [Nat.cast_pow] using hM,?_,?_⟩
  · push_cast
    have hpp : (p:ℝ)^2+p ≤ 2*(p:ℝ)^2 := by nlinarith
    apply lt_of_le_of_lt _ hp
    calc
      _ ≤ (p:ℝ)^2*((4+η)*(a^p * (2*(p:ℝ)^2))) :=
        mul_le_mul hMN (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp
          (by positivity)) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  · push_cast
    have hlow : r*(p:ℝ)^2 < M + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_left hp' (show 0 < (p:ℝ) by linarith)
    nlinarith only [hlow,hmul,hpn]

theorem window_upper {ι : Type*} (A : ι → Set ℕ) {l : ℝ} {c : T} (hl : l ≤ 1)
    (h : Window (fun μ => ∀ i, Realized (A i) μ) c l) :
    l ≤ lowerDensity (⋂ i, D_A (A i)) := by
  obtain ⟨η,hη,hw⟩ := h
  by_contra! hb
  obtain ⟨b,hb,hbl⟩ := exists_between hb
  obtain ⟨r,hbr,hr⟩ := exists_between hbl
  obtain ⟨a,ha,ha1,ha'⟩ := shrink (show 0 < (l-r)/4 by linarith)
  have hb0 := (density_nonneg _).trans hb.le
  obtain ⟨N,M,p,hp,hm,hM,hsmall,hbound⟩ := params hη ha ha1 hb0 hbr (hr.le.trans hl)
  apply hb.not_ge
  apply density_ge (N:=N+p+p) (by omega)
  intro z
  exact hbound.trans (by exact_mod_cast finite_count A hη hr (hr.le.trans hl) ha ha' hw hp hm hM hsmall z)

theorem width_upper {ι : Type*} (A : ι → Set ℕ) :
    width (fun μ => ∀ i, Realized (A i) μ) ≤ lowerDensity (⋂ i, D_A (A i)) := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro l hl
  rcases hl with h | ⟨_,hl,c,hw⟩
  · subst l; exact density_nonneg _
  · exact window_upper A hl hw

end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

theorem abs_sin_int : (∫ t : ℝ in 0..2*π, |sin t|) = 4 := by
  have hf : Continuous (fun t : ℝ => |sin t|) := continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2*π))]
  have h₁ : (∫ t : ℝ in 0..π, |sin t|) = ∫ t : ℝ in 0..π, sin t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le pi_pos.le]
    intro t ht
    exact abs_of_nonneg (sin_nonneg_of_mem_Icc ht)
  have h₂ : (∫ t : ℝ in π..2*π, |sin t|) = ∫ t : ℝ in π..2*π, -sin t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π)]
    intro t ht
    have hu : t-π ∈ Set.Icc 0 π := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hv := sin_nonneg_of_mem_Icc hu
    rw [sin_sub_pi] at hv
    exact abs_of_nonpos (by linarith)
  rw [h₁,h₂,intervalIntegral.integral_neg,integral_sin,integral_sin,cos_zero,cos_pi,cos_two_pi]
  norm_num

theorem avg_im (c R : ℝ) (hr : 0 ≤ R) :
    circleAverage (fun z : ℂ => |z.im|) (c:ℂ) R = 2*R/π := by
  rw [circleAverage_def,smul_eq_mul]
  simp only [circleMap,Complex.add_im, Complex.ofReal_im,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im,zero_add, abs_mul,abs_of_nonneg hr]
  rw [intervalIntegral.integral_const_mul,abs_sin_int]
  ring

theorem log_avg {g : ℂ → ℂ} {R l c : ℝ} (hr : 0 < R) (hl : 0 ≤ l)
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (hb : ∀ z ∈ sphere (c:ℂ) |R|, ‖g z‖ ≤ 2 * exp (π*l*|z.im|)) :
    circleAverage (fun z => log ‖g z‖) (c:ℂ) R ≤ log 2 + 2*l*R := by
  have h₁ : CircleIntegrable (fun z => log ‖g z‖) c R :=
    (hg.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have h₂ : CircleIntegrable (fun z : ℂ => (π*l) • |z.im|) c R := by fun_prop
  have h₃ : CircleIntegrable (fun _ : ℂ => log 2) c R := by fun_prop
  calc
    _ ≤ circleAverage (fun z : ℂ => log 2 + (π*l) • |z.im|) c R := by
      apply circleAverage_mono h₁ (h₃.add h₂)
      intro z hz
      rw [Pi.add_apply,smul_eq_mul]
      by_cases h : g z = 0
      · rw [h,norm_zero,log_zero]
        exact add_nonneg (log_nonneg (by norm_num)) (by positivity)
      · have ht := log_le_log (norm_pos_iff.mpr h) (hb z hz)
        rwa [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
    _ = _ := by
      rw [circleAverage_fun_add h₃ h₂,circleAverage_const,circleAverage_fun_smul,avg_im c R hr.le,
        smul_eq_mul]
      have := pi_ne_zero
      field_simp

theorem order_lb {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {c : ℂ} (hc : g c ≠ 0) {z : ℂ} (hz : g z = 0)
    {S : Set ℂ} (hs : z ∈ S) :
    (1 : ℤ) ≤ divisor g S z := by
  have h₀ : analyticOrderAt g c ≠ ⊤ := by
    rw [(hg c trivial).analyticOrderAt_eq_zero.mpr hc];simp
  have h₁ := hg.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ c) (Set.mem_univ z) h₀
  have h₂ : analyticOrderAt g z ≠ 0 := by simp [(hg z trivial).analyticOrderAt_eq_zero,hz]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h₁
  have hk' : k ≠ 0 := by intro e; simp [← hk,e] at h₂
  rw [(hg.mono (Set.subset_univ S)).divisor_apply hs,← hk]
  simp
  omega
end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

def score (S : Finset ℤ) (c R : ℝ) :=
  ∑ d ∈ S, log (R / |c-(d:ℝ)|)

theorem zeros_budget {g : ℂ → ℂ} {R l c : ℝ} (hr : 0 < R) (hl : 0 ≤ l)
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (hc : 1/4 ≤ ‖g c‖)
    (hb : ∀ z ∈ sphere (c:ℂ) |R|, ‖g z‖ ≤ 2 * exp (π*l*|z.im|))
    (S : Finset ℤ) (hz : ∀ d ∈ S, |c-(d:ℝ)| ≤ R ∧ g d = 0) :
    score S c R ≤ log 2 + 2*l*R - log (1/4) := by
  classical
  let K := closedBall (c:ℂ) |R|
  have hK : AnalyticOnNhd ℂ g K := hg.mono (Set.subset_univ _)
  have h₀ : g c ≠ 0 := norm_pos_iff.mp (by linarith)
  let w (u : ℂ) := (divisor g K u:ℝ)*log (R*‖(c:ℂ)-u‖⁻¹)
  have hw (u : ℂ) : 0 ≤ w u := by
    by_cases he : u = c
    · simp [w,he]
    by_cases hu : u ∈ K
    · have hu' : ‖(c:ℂ)-u‖ ≤ R := by
        simpa only [K,mem_closedBall,dist_eq_norm',abs_of_pos hr] using hu
      have hu0 := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      apply mul_nonneg
      · exact_mod_cast hK.divisor_nonneg u
      · apply log_nonneg
        rwa [← div_eq_mul_inv,one_le_div hu0]
    · simp [w,Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hfin : Function.HasFiniteSupport w := by
    apply ((divisor g K).finiteSupport (isCompact_closedBall ..)).subset
    intro u hu
    simp only [Function.mem_support,w] at hu ⊢
    exact fun h => hu (by rw [h];simp)
  have ht : score S c R ≤ ∑ᶠ u, w u := by
    let f (n : ℤ) : ℂ := n
    let F := S.image f ∪ hfin.toFinset
    have hsub : Function.support w ⊆ (F : Set ℂ) := by
      intro u hu
      exact mem_union.mpr (Or.inr (hfin.mem_toFinset.mpr hu))
    rw [finsum_eq_sum_of_support_subset _ hsub]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S.image f ⊆ F from subset_union_left) (fun u _ _ => hw u))
    have hinj : Set.InjOn f (S : Set ℤ) := by
      intro x _ y _ h; simpa [f] using h
    rw [sum_image hinj]
    apply sum_le_sum
    intro d hd
    obtain ⟨h₁,h₂⟩ := hz d hd
    have hn : ‖(c:ℂ)-d‖ = |c-(d:ℝ)| := by
      rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hu : (d:ℂ) ∈ K := by
      simpa only [K,mem_closedBall,dist_eq_norm',abs_of_pos hr,hn] using h₁
    have hne : c ≠ (d:ℝ) := by
      intro h
      apply h₀
      rw [h,Complex.ofReal_intCast,h₂]
    have hpos := log_nonneg ((one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr h₁)
    dsimp only [f,w]
    rw [hn,← div_eq_mul_inv]
    exact le_mul_of_one_le_left hpos (by exact_mod_cast order_lb hg h₀ h₂ hu)
  have hj := hK.circleAverage_log_norm h₀
  have htop := log_avg hr hl hg hb
  have hlog := log_le_log (by norm_num) hc
  change circleAverage (fun z => log ‖g z‖) c R = (∑ᶠ u, w u) + log ‖g c‖ at hj
  linarith
end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

open Classical in
def nodes (D : Set ℤ) (z : ℤ) (r : ℕ) : Finset ℤ :=
  ((Ico (z+1-r) (z+1+r)).filter (· ∈ D)).erase 0

theorem nodes_spec {D : Set ℤ} {z d : ℤ} {r : ℕ} :
    d ∈ nodes D z r ↔ d ≠ 0 ∧ z+1-r ≤ d ∧ d < z+1+r ∧ d ∈ D := by
  classical
  simp only [nodes, mem_erase,mem_filter,mem_Ico,and_assoc]

theorem nodes_mono {D : Set ℤ} {z : ℤ} {r s : ℕ} (h : r ≤ s) : nodes D z r ⊆ nodes D z s := by
  intro d hd
  obtain ⟨hn,hl,hu,ha⟩ := nodes_spec.mp hd
  exact nodes_spec.mpr ⟨hn,by omega,by omega,ha⟩

theorem nodes_abs {D : Set ℤ} {c : ℝ} {d : ℤ} {r : ℕ} (h : d ∈ nodes D ⌊c⌋ r) :
    |c-(d:ℝ)| ≤ r := by
  obtain ⟨_,hl,hu,_⟩ := nodes_spec.mp h
  have h₁ : (⌊c⌋ : ℝ)+1-r ≤ d := by exact_mod_cast hl
  have h₂ : (d : ℝ) ≤ (⌊c⌋ : ℝ)+r := by exact_mod_cast (show d ≤ ⌊c⌋+(r:ℤ) by omega)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le c,Int.lt_floor_add_one c]

theorem box_add (D : Set ℤ) (z : ℤ) (a b : ℕ) :
    boxCount D z (a+b) = boxCount D z a + boxCount D (z+a) b := by
  classical
  let f (x y : ℤ) := (Ico x y).filter (· ∈ D)
  have he : f z (z+↑(a+b:ℕ)) = f z (z+a) ∪ f (z+a) (z+a+b) := by
    ext d
    simp only [f,mem_filter,mem_Ico,mem_union]
    by_cases hd : d ∈ D <;> simp [hd]; omega
  have hd : Disjoint (f z (z+a)) (f (z+a) (z+a+b)) := by
    rw [Finset.disjoint_left]
    intro i hl hu
    exact (mem_Ico.mp (mem_filter.mp hl).1).2.not_ge (mem_Ico.mp (mem_filter.mp hu).1).1
  change (f z (z+↑(a+b:ℕ))).card = _
  rw [he,card_union_of_disjoint hd]
  rfl

theorem nodes_many {D : Set ℤ} {B : ℕ} {b : ℝ}
    (hb : ∀ z, b * B ≤ (boxCount D z B : ℝ)) (z : ℤ) (j : ℕ) :
    2*b*(j*B:ℕ) - 1 ≤ ((nodes D z (j*B)).card : ℝ) := by
  classical
  have ht (n : ℕ) (a : ℤ) : b * (n*B:ℕ) ≤ (boxCount D a (n*B):ℝ) := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,box_add,Nat.cast_add,Nat.cast_add,mul_add]
      exact add_le_add (ih a) (hb _)
  let r := j*B
  let u := z+1-r
  have hc : boxCount D u (r+r) ≤ (nodes D z r).card + 1 := by
    unfold boxCount nodes
    rw [show u+↑(r+r:ℕ) = z+1+r by unfold u; omega]
    let F := (Ico u (z+1+r)).filter (· ∈ D)
    change F.card ≤ (F.erase 0).card + 1
    by_cases hh : (0:ℤ) ∈ F
    · rw [card_erase_of_mem hh];omega
    · rw [erase_eq_of_notMem hh];omega
  have h₁ := ht (j+j) u
  rw [Nat.add_mul] at h₁
  have h₂ : (boxCount D u (r+r):ℝ) ≤ (nodes D z r).card + (1:ℝ) := by exact_mod_cast hc
  dsimp only [r] at h₂
  rw [Nat.cast_add] at h₁
  linarith

theorem score_nonneg {D : Set ℤ} (c : ℝ) (r : ℕ) (_hr : 0 < r)
    (hn : ∀ d ∈ nodes D ⌊c⌋ r, c ≠ (d:ℝ)) :
    0 ≤ score (nodes D ⌊c⌋ r) c r := by
  apply sum_nonneg
  intro d hd
  exact log_nonneg ((one_le_div (abs_pos.mpr (sub_ne_zero.mpr (hn d hd)))).mpr (nodes_abs hd))

theorem score_diff {D : Set ℤ} (c : ℝ) {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (hn : ∀ d ∈ nodes D ⌊c⌋ s, c ≠ (d:ℝ)) :
    score (nodes D ⌊c⌋ r) c r + ((nodes D ⌊c⌋ r).card : ℝ) * (1 - (r:ℝ)/s)
      ≤ score (nodes D ⌊c⌋ s) c s := by
  have hr' : (0:ℝ) < r := by positivity
  have hs' : (0:ℝ) < s := by exact_mod_cast hr.trans_le hrs
  have ht := Real.log_le_sub_one_of_pos (div_pos hr' hs')
  rw [log_div hr'.ne' hs'.ne'] at ht
  unfold score
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (nodes_mono (D:=D) (z:=⌊c⌋) hrs) ?_)
  · rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hu := (abs_pos.mpr (sub_ne_zero.mpr (hn d (nodes_mono hrs hd)))).ne'
    rw [log_div hr'.ne' hu,log_div hs'.ne' hu]
    linarith
  · intro d hd _
    exact log_nonneg ((one_le_div (abs_pos.mpr (sub_ne_zero.mpr (hn d hd)))).mpr (nodes_abs hd))

end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

theorem score_growth {D : Set ℤ} {B : ℕ} {t b : ℝ} (hB : 0 < B) (ht : t < b)
    (hb : ∀ z, b * B ≤ (boxCount D z B : ℝ)) :
    ∃ J : ℕ, 0 < J ∧ ∀ k : ℕ, ∀ c : ℝ,
      (∀ d ∈ nodes D ⌊c⌋ ((J+k)*B), c ≠ (d:ℝ)) →
      2*t*B*k ≤ score (nodes D ⌊c⌋ ((J+k)*B)) c ((J+k)*B:ℕ) := by
  have hd : 0 < 2*(b-t)*B := by have := sub_pos.mpr ht; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt ((2*t*B+1)/(2*(b-t)*B))
  rw [div_lt_iff₀ hd] at hj
  refine ⟨j+1,by omega,?_⟩
  intro k
  induction k with
  | zero =>
    intro c hn
    rw [Nat.cast_zero,mul_zero]
    exact score_nonneg c _ (by positivity) hn
  | succ k ih =>
    intro c hn
    let n := j+1+k
    have hn' : 0 < n := by dsimp [n];omega
    have hl : n*B ≤ (n+1)*B := Nat.mul_le_mul_right B (by omega)
    have hp := ih c (fun d hd => hn d (nodes_mono hl hd))
    have hstep := score_diff (D:=D) c (Nat.mul_pos hn' hB) hl hn
    have hrat : 1 - ((n*B:ℕ):ℝ)/(( (n+1)*B:ℕ):ℝ) = 1 / ((n:ℝ)+1) := by
      push_cast
      field_simp
      ring
    have hJ : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by dsimp [n];omega)
    have hbig := hj.trans_le (mul_le_mul_of_nonneg_right hJ hd.le)
    have hm := nodes_many hb ⌊c⌋ n
    rw [Nat.cast_mul] at hm
    have hinc : 2*t*B ≤ ((nodes D ⌊c⌋ (n*B)).card:ℝ)*(1/((n:ℝ)+1)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith only [hbig,hm]
    rw [hrat] at hstep
    apply le_trans _ hstep
    rw [Nat.cast_succ,mul_add,mul_one]
    exact add_le_add hp hinc

theorem finite_uniqueness {D : Set ℤ} {l : ℝ} (hl : 0 < l)
    (hd : l < lowerDensity D) :
    ∃ R : ℕ, 0 < R ∧ ∀ (g : ℂ → ℂ) (c : ℝ),
      AnalyticOnNhd ℂ g Set.univ → 1/4 ≤ ‖g c‖ →
      (∀ z ∈ sphere (c:ℂ) |(R:ℝ)|, ‖g z‖ ≤ 2 * exp (π*l*|z.im|)) →
      (∀ d ∈ nodes D ⌊c⌋ R, g d = 0) → False := by
  have hex : {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)}.Nonempty :=
    ⟨0,1,by decide,fun z => by simp⟩
  obtain ⟨b,⟨B,hB,hb⟩,hlb⟩ := exists_lt_of_lt_csSup hex hd
  obtain ⟨t,hlt,htb⟩ := exists_between hlb
  obtain ⟨J,hJ,hg⟩ := score_growth hB htb hb
  have hp : 0 < 2*(t-l)*B := by have := sub_pos.mpr hlt; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((log 2-log (1/4)+2*l*J*B)/(2*(t-l)*B))
  rw [div_lt_iff₀ hp] at hk
  refine ⟨(J+k)*B,by positivity,?_⟩
  intro g c ha hc hu hz
  have he : g c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh := hg k c (by
    intro d hd h
    apply he
    rw [h,Complex.ofReal_intCast,hz d hd])
  have htop := zeros_budget (by positivity) hl.le ha hc hu (nodes D ⌊c⌋ ((J+k)*B))
      (fun d hd => ⟨nodes_abs hd,hz d hd⟩)
  have H := hh.trans htop
  push_cast at H
  linarith only [hk,H]

end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

def lag (S : Finset ℤ) (d : ℤ) (z : ℂ) :=
  ∏ k ∈ S.erase d, (z-(k:ℂ)) / ((d:ℂ)-k)

def fixSamples (S : Finset ℤ) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ d ∈ S, f d * lag S d z

theorem fix_analytic (S : Finset ℤ) (f : ℂ → ℂ) :
    AnalyticOnNhd ℂ (fixSamples S f) Set.univ := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
  unfold fixSamples lag
  fun_prop

theorem fixed (f : ℂ → ℂ) {S : Finset ℤ} {d : ℤ} (hd : d ∈ S) :
    fixSamples S f d = f d := by
  unfold fixSamples
  rw [sum_eq_single_of_mem d hd]
  · have hl : lag S d d = 1 := by
      apply prod_eq_one
      intro k hk
      have hn := (mem_erase.mp hk).1
      exact div_self (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn))
    rw [hl,mul_one]
  · intro k _ h
    have hz : lag S k d = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, hd⟩)
      simp
    simp [hz]

theorem int_sep {d k : ℤ} (h : d ≠ k) : 1 ≤ ‖(d:ℂ)-k‖ := by
  rw [← Int.cast_sub,Complex.norm_intCast]
  exact_mod_cast (show 1 ≤ |d-k| by have h0 := abs_pos.mpr (sub_ne_zero.mpr h);omega)

theorem fix_bound {D : Set ℤ} {c : ℝ} {R : ℕ} (hr : 0 < R)
    {ε : ℝ} (he : 0 < ε) {f : ℂ → ℂ} (hf : ∀ d ∈ nodes D ⌊c⌋ R, ‖f d‖ ≤ ε)
    (z : ℂ) (hz : ‖z-c‖ ≤ R) :
    ‖fixSamples (nodes D ⌊c⌋ R) f z‖ ≤ 2*R * (ε * ((2:ℝ)*R)^(2*R)) := by
  classical
  let S := nodes D ⌊c⌋ R
  have hc : S.card ≤ 2*R := by
    unfold S nodes
    apply (card_erase_le ..).trans
    apply (card_filter_le _ _).trans
    rw [Int.card_Ico];omega
  have ht : (1:ℝ) ≤ 2*R := by exact_mod_cast (show 1 ≤ 2*R by omega)
  have hl (d : ℤ) : ‖lag S d z‖ ≤ ((2:ℝ)*R)^(2*R) := by
    unfold lag
    rw [norm_prod]
    calc
      _ ≤ ∏ _k ∈ S.erase d, ((2:ℝ)*R) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro k hk
        obtain ⟨hn,hm⟩ := mem_erase.mp hk
        have hh := int_sep (Ne.symm hn)
        rw [norm_div]
        apply le_trans (div_le_self (norm_nonneg _) hh)
        apply (norm_sub_le_norm_sub_add_norm_sub _ (c:ℂ) _).trans
        rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        linarith [nodes_abs hm]
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ ht ((card_erase_le ..).trans hc)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ S, ε * ((2:ℝ)*R)^(2*R) := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      exact mul_le_mul (hf d hd) (hl d) (by positivity) he.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem sample_unit {D : Set ℤ} {l : ℝ} (hl : 0 < l) (hd : l < lowerDensity D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : ℂ → ℂ) (c : ℝ),
      AnalyticOnNhd ℂ f Set.univ → 1/2 ≤ ‖f c‖ →
      (∀ z : ℂ, ‖f z‖ ≤ exp (π*l*|z.im|)) →
      ∃ d ∈ D, d ≠ 0 ∧ ε < ‖f d‖ := by
  obtain ⟨R,hR,h⟩ := finite_uniqueness hl hd
  let ε := 1 / (4*(2*R)*((2:ℝ)*R)^(2*R))
  have hp : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hp,?_⟩
  intro f c hf hc hb
  by_contra! hsmall
  let S := nodes D ⌊c⌋ R
  let g (z : ℂ) := f z - fixSamples S f z
  have hs (z : ℂ) (hz : ‖z-c‖ ≤ R) : ‖fixSamples S f z‖ ≤ 1/4 := by
    apply (fix_bound (D:=D) hR hp _ z hz).trans
    · unfold ε; field_simp; exact le_rfl
    · intro d hh
      exact hsmall _ (nodes_spec.mp hh).2.2.2 (nodes_spec.mp hh).1
  apply h g c (hf.sub (fix_analytic S f))
  · apply le_trans _ (norm_sub_norm_le _ _)
    linarith [hs c (by simp)]
  · intro z hz
    have hz' : ‖z-c‖ ≤ R := by
      rw [mem_sphere,dist_eq_norm,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ))] at hz
      exact hz.le
    apply (norm_sub_le _ _).trans
    linarith [hb z,hs z hz',one_le_exp (show 0 ≤ π*l*|z.im| by positivity)]
  · intro d he
    unfold g
    rw [fixed f (show d ∈ S from he),sub_self]
end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

theorem Bernstein_up {F : ℂ → ℂ} (hd : Differentiable ℂ F) {C M a : ℝ}
    (he : ∀ z : ℂ, ‖F z‖ ≤ C * exp (a*|z.im|)) (hm : ∀ x : ℝ, ‖F x‖ ≤ M)
    {w : ℂ} (hw : 0 ≤ w.im) : ‖F w‖ ≤ M * exp (a*|w.im|) := by
  let G := fun z : ℂ => F (Complex.I*z) * Complex.exp (-(a:ℂ)*z)
  have hG (z : ℂ) : ‖G z‖ = ‖F (Complex.I*z)‖ * exp (-(a*z.re)) := by
    simp only [G,norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  have hC (z : ℂ) (hz : 0 ≤ z.re) : ‖G z‖ ≤ C := by
    rw [hG,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    simpa only [Complex.mul_im,Complex.I_im,Complex.I_re,zero_mul,one_mul,zero_add,
      abs_of_nonneg hz] using he (Complex.I*z)
  have hv : Differentiable ℂ G := by unfold G;fun_prop
  have haxis (x : ℝ) : ‖G (x * Complex.I)‖ ≤ M := by
    rw [hG,← mul_assoc,mul_comm Complex.I, mul_assoc,Complex.I_mul_I]
    simpa using hm (-x)
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real
    (f:=G) hv.diffContOnCl
    (by
      refine ⟨0,by norm_num,0,Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self
        (s := {z : ℂ | 0 < z.re}))] with z hz
      simpa using hC z (le_of_lt hz))
    (by
      refine ⟨C,?_⟩
      change ∀ᶠ x : ℝ in atTop, ‖G x‖ ≤ C
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact hC x hx)
    haxis (z := -Complex.I*w) (by simp [Complex.mul_re,hw])
  rw [hG,← mul_assoc, mul_neg,Complex.I_mul_I, neg_neg,one_mul] at h
  rw [abs_of_nonneg hw, ← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  simpa [Complex.mul_re] using h

theorem sharp_type {F : ℂ → ℂ} (hd : Differentiable ℂ F) {C M a : ℝ}
    (he : ∀ z : ℂ, ‖F z‖ ≤ C * exp (a*|z.im|)) (hm : ∀ x : ℝ, ‖F x‖ ≤ M)
    (w : ℂ) : ‖F w‖ ≤ M * exp (a*|w.im|) := by
  by_cases hw : 0 ≤ w.im
  · exact Bernstein_up hd he hm hw
  have hd' : Differentiable ℂ (fun z => F (-z)) := hd.comp differentiable_neg
  have he' (z : ℂ) : ‖F (-z)‖ ≤ C * exp (a * |z.im|) := by simpa using he (-z)
  have hm' (x : ℝ) : ‖F (-(x:ℂ))‖ ≤ M := by simpa using hm (-x)
  simpa using Bernstein_up hd' he' hm' (w := -w) (by simp;linarith)

theorem sample_bound {D : Set ℤ} {l : ℝ} (hl : 0 < l) (hd : l < lowerDensity D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : ℂ → ℂ) (C Y : ℝ),
      Differentiable ℂ F → (∀ z : ℂ, ‖F z‖ ≤ C * exp (π*l*|z.im|)) →
      0 ≤ Y → (∀ d ∈ D, d ≠ 0 → ‖F d‖ ≤ Y) →
      ∀ k : ℤ, ε * ‖F k‖ ≤ Y := by
  obtain ⟨ε,hε,h⟩ := sample_unit hl hd
  refine ⟨ε,hε,?_⟩
  intro F C Y hf he hy hs k
  let M := ⨆ x : ℝ, ‖F x‖
  have hb : BddAbove (Set.range fun x : ℝ => ‖F x‖) := by
    refine ⟨C,?_⟩
    rintro _ ⟨x,rfl⟩
    simpa using he x
  have hm (x : ℝ) : ‖F x‖ ≤ M := le_ciSup hb x
  have hk : ‖F k‖ ≤ M := by simpa using hm k
  apply le_trans (mul_le_mul_of_nonneg_left hk hε.le)
  by_cases hm0 : 0 < M
  · obtain ⟨c,hc⟩ := exists_lt_of_lt_ciSup (show M/2 < M by linarith)
    let f (z : ℂ) := F z / M
    have hdif : Differentiable ℂ f := hf.div_const _
    have hnorm (z : ℂ) : ‖f z‖ = ‖F z‖ / M := by
      unfold f
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm0]
    obtain ⟨d,hd',hd0,hh⟩ := h f c (fun z _ => hdif.analyticAt z)
      (by rw [hnorm,le_div_iff₀ hm0];linarith)
      (by intro z; rw [hnorm,div_le_iff₀ hm0,mul_comm]; exact sharp_type hf he hm z)
    rw [hnorm,lt_div_iff₀ hm0] at hh
    exact hh.le.trans (hs d hd' hd0)
  · exact (mul_nonpos_of_nonneg_of_nonpos hε.le (not_lt.mp hm0)).trans hy

end Waves332

open MeasureTheory Filter Topology Metric Finset Real MeromorphicOn MeromorphicAt
open scoped ComplexConjugate
namespace Waves332

def rate (t : ℝ) : ℂ := 2 * π * Complex.I * t

def integrand (f : Cx) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (rate t * z) * f (t:T)

def extendFT (f : Cx) (z : ℂ) := ∫ t in (-(1/2):ℝ)..(1/2:ℝ), integrand f z t

theorem param_diff (F g : ℂ → ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hc : ∀ z, Continuous (F z)) (hc' : ∀ z, Continuous (g z))
    (ht : Continuous (fun p : ℂ × ℝ => ‖g p.1 p.2‖))
    (hd : ∀ t x, HasDerivAt (fun y => F y t) (g x t) x) :
    Differentiable ℂ (fun z => ∫ t in a..b, F z t) := by
  intro z
  let s := closedBall z 1 ×ˢ Set.Icc a b
  have hs : IsCompact s := (isCompact_closedBall ..).prod isCompact_Icc
  have hne : s.Nonempty := ⟨(z,a),mem_closedBall_self (by norm_num), le_rfl,hab⟩
  obtain ⟨u,_,hu⟩ := hs.exists_isMaxOn hne ht.continuousOn
  have hu' (t : ℝ) (ht' : t ∈ Set.uIoc a b) (x : ℂ) (hx : x ∈ closedBall z 1) :
      ‖g x t‖ ≤ ‖g u.1 u.2‖ := by
    rw [Set.uIoc_of_le hab] at ht'
    exact hu (show (x,t) ∈ s from ⟨hx,ht'.1.le,ht'.2⟩)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=F) (F':=g) (x₀:=z) (a:=a) (b:=b)
    (bound:=fun _ => ‖g u.1 u.2‖) (closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun x => (hc x).aestronglyMeasurable))
    ((hc z).intervalIntegrable ..) (hc' z).aestronglyMeasurable
    (Eventually.of_forall hu') intervalIntegrable_const
    (Eventually.of_forall (fun t _ x _ => hd t x))).2.differentiableAt

theorem extend_diff (f : Cx) : Differentiable ℂ (extendFT f) := by
  let g (z : ℂ) (t : ℝ) := Complex.exp (rate t * z) * rate t * f (t:T)
  apply param_diff (integrand f) g _ _ (by norm_num)
  · intro z; unfold integrand rate;fun_prop
  · intro z; unfold g rate;fun_prop
  · unfold g rate;fun_prop
  · intro t x
    simpa [integrand,g] using (((hasDerivAt_id' x).const_mul (rate t)).cexp.mul_const
      (f (t:T)))

theorem extend_bound {l : ℝ} (_hl : 0 < l) {f : Cx} (h : ∀ x, x ∉ ball (0:T) (l/2) → f x = 0)
    (z : ℂ) : ‖extendFT f z‖ ≤ ‖f‖ * exp (π*l*|z.im|) := by
  have hh (x : ℝ) (hx : x ∈ Set.uIoc (-(1/2):ℝ) (1/2:ℝ)) :
      ‖integrand f z x‖ ≤ ‖f‖ * exp (π*l*|z.im|) := by
    unfold integrand
    rw [norm_mul,mul_comm]
    by_cases he : (x:T) ∈ ball (0:T) (l/2)
    · rw [Set.uIoc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
      have hx' : |x| < l/2 := by
        rw [mem_ball,dist_zero_right,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
          (by rw [abs_one];exact abs_le.mpr ⟨hx.1.le,hx.2⟩)] at he
        exact he
      apply mul_le_mul (f.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
      rw [Complex.norm_exp,exp_le_exp]
      have hr : (rate x * z).re = -(2*π*x*z.im) := by
        simp [rate,Complex.mul_re,Complex.mul_im]

      rw [hr]
      apply (neg_le_abs _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [mul_lt_mul_of_pos_left hx' pi_pos]
    · rw [h _ he,norm_zero,zero_mul];positivity
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hh
  norm_num at H
  exact H

theorem extend_integer (f : Cx) (d : ℤ) : extendFT f d = avg m (f * χ d) := by
  have he : avg m (f * χ d) = fourierCoeff f (-d) := by
    simp only [avg,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.mul_apply,
      fourierCoeff,neg_neg,smul_eq_mul,χ,m,mul_comm]
  rw [he, fourierCoeff_eq_intervalIntegral f (-d) (-(1/2:ℝ))]
  rw [neg_neg,show -(1/2:ℝ)+1 = 1/2 by norm_num,div_one,one_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [integrand,smul_eq_mul,fourier_coe_apply]
  simp only [rate,Complex.ofReal_one,div_one]
  ring_nf

theorem sample_circle {D : Set ℤ} {l : ℝ} (hl : 0 < l) (hd : l < lowerDensity D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Cx, (∀ x, x ∉ ball (0:T) (l/2) → f x = 0) →
      ∀ Y : ℝ, 0 ≤ Y → (∀ d ∈ D, d ≠ 0 → ‖avg m (f * χ d)‖ ≤ Y) →
      ∀ k : ℤ, ε * ‖avg m (f * χ k)‖ ≤ Y := by
  obtain ⟨ε,hε,hs⟩ := sample_bound hl hd
  refine ⟨ε,hε,?_⟩
  intro f hf Y hy hd k
  rw [← extend_integer]
  exact hs _ _ _ (extend_diff f) (extend_bound hl hf) hy
    (fun d h hn => by rw [extend_integer];exact hd d h hn) k

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

open Classical
abbrev SeqB := BoundedContinuousFunction ℤ ℂ

def samples (D : Set ℤ) : Cx →ₗ[ℂ] SeqB where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun d => if d ∈ D ∧ d ≠ 0 then avg m (f * χ d) else 0) ‖f‖ (by
      intro d
      split
      · apply (avg_le ..).trans
        exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) <|
          (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (χnorm d x).le)
      · simp)
  map_add' f g := by
    ext d
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      add_apply,add_mul,map_add]
    split <;> simp
  map_smul' a f := by
    ext d
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      smul_apply,smul_mul_assoc,map_smul,RingHom.id_apply]
    split <;> simp

theorem samples_apply (D : Set ℤ) (f : Cx) (d : ℤ) :
    samples D f d = if d ∈ D ∧ d ≠ 0 then avg m (f * χ d) else 0 := rfl

def onArc (l : ℝ) : Submodule ℂ Cx where
  carrier := {f | ∀ x, x ∉ ball (0:T) (l/2) → f x = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb x hx := by rw [ContinuousMap.add_apply,ha x hx,hb x hx,add_zero]
  smul_mem' a f hf x hx := by rw [ContinuousMap.smul_apply,hf x hx,smul_zero]

theorem dual_factor {V E : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : V →ₗ[ℂ] E) (L : V →ₗ[ℂ] ℂ)
    (h : ∀ v, ‖L v‖ ≤ ‖S v‖) :
    ∃ G : E →L[ℂ] ℂ, ‖G‖ ≤ 1 ∧ ∀ v, G (S v) = L v := by
  let W := LinearMap.range S
  have ex (w : W) : ∃ v, S v = (w:E) := w.property
  choose p hp using ex
  have eq {w : W} {v : V} (hv : S v = (w:E)) : L (p w) = L v := by
    have hh := h (p w - v)
    rw [map_sub,map_sub,hp,hv,sub_self,norm_zero,norm_le_zero_iff,sub_eq_zero] at hh
    exact hh
  let P : W →ₗ[ℂ] ℂ := {
    toFun := fun w => L (p w)
    map_add' := by intro a b; rw [← map_add]; exact eq (by rw [map_add,hp,hp];rfl)
    map_smul' := by intro a b; rw [RingHom.id_apply,← map_smul]; exact eq (by rw [map_smul,hp];rfl) }
  have bound (w : W) : ‖P w‖ ≤ 1 * ‖w‖ := by
    change ‖L (p w)‖ ≤ _
    rw [one_mul]
    exact (h _).trans (by rw [hp]; exact le_rfl)
  let U := P.mkContinuous 1 bound
  obtain ⟨G,hG,hn⟩ := exists_extension_norm_eq W U
  refine ⟨G, hn.le.trans (U.opNorm_le_bound zero_le_one bound),fun v => ?_⟩
  exact (hG ⟨S v,v,rfl⟩).trans (eq rfl)

def basisB (d : ℤ) : SeqB :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if n=d then 1 else 0)
    1 (by intro n;split <;> simp)

theorem trunc_eq (F : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    (∑ d ∈ F, a d • basisB d : SeqB) n = if n ∈ F then a n else 0 := by
  simp [basisB]

theorem dual_sum (G : SeqB →L[ℂ] ℂ) (hg : ‖G‖ ≤ 1) (F : Finset ℤ) :
    ∑ d ∈ F, ‖G (basisB d)‖ ≤ 1 := by
  let a (d : ℤ) : ℂ := (‖G (basisB d)‖ : ℂ) / G (basisB d)
  have ha (d) : ‖a d‖ ≤ 1 := by
    unfold a
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact div_self_le_one _
  let v : SeqB := ∑ d ∈ F, a d • basisB d
  have hv : ‖v‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro n
    unfold v
    rw [trunc_eq]
    split
    · exact ha n
    · simp
  have he : G v = ↑(∑ d ∈ F, ‖G (basisB d)‖) := by
    unfold v
    rw [map_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro d _
    rw [map_smul,smul_eq_mul]
    by_cases h : G (basisB d) = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  have hh := (G.le_opNorm v).trans <| mul_le_of_le_one_left (norm_nonneg _) hg
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
  exact hh.trans hv

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

open scoped Classical

theorem sample_series (D : Set ℤ) (f : Cx) :
    HasSum (fun d : ℤ => samples D f d • basisB d) (samples D f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp,he⟩ := approx f hε
  obtain ⟨R,hR⟩ := band hp
  filter_upwards [eventually_ge_atTop (Icc (-(R:ℤ)) (R:ℤ))] with F hF
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ he
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro d
  rw [sub_apply,trunc_eq]
  by_cases hd : d ∈ F
  · simp [hd]
  rw [ite_eq_right hd,zero_sub,norm_neg,samples_apply]
  have h0 : avg m (p * χ d) = 0 := by
    rw [mul_comm,← neg_neg d]
    apply hR
    intro n h₁ h₂
    have hn : -n ≠ 0 := by
      intro hz
      apply hd
      apply hF
      rw [mem_Icc];omega
    exact (m_char _).trans (ite_eq_right hn)
  split
  · rw [← sub_zero (avg m _),← h0,← map_sub,← sub_mul]
    apply (avg_le ..).trans
    exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) <|
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (χnorm d x).le)
  · simp

def SparseB (D : Set ℤ) (b : ℤ → ℂ) : Prop :=
  (∀ d, b d ≠ 0 → d ∈ D ∧ d ≠ 0) ∧ ∀ F : Finset ℤ, ∑ d ∈ F, ‖b d‖ ≤ 1/4

theorem sparse_series (D : Set ℤ) (G : SeqB →L[ℂ] ℂ) (hg : ‖G‖ ≤ 1) :
    ∃ b, SparseB D b ∧ ∀ f : Cx,
      HasSum (fun d => b d * avg m (f * χ d)) (G (samples D f) / 4) := by
  let b (d : ℤ) := if d ∈ D ∧ d ≠ 0 then G (basisB d) / 4 else 0
  refine ⟨b,⟨fun d h => by by_contra hn; exact h (ite_eq_right hn),?_⟩,?_⟩
  · intro F
    apply le_trans _ (div_le_div_of_nonneg_right (dual_sum G hg F) (by norm_num : (0:ℝ) ≤ 4))
    rw [sum_div]
    apply sum_le_sum
    intro d _
    unfold b
    split
    · simp
    · simp; positivity
  · intro f
    have h := ((sample_series D f).map G G.continuous).div_const 4
    convert h using 1
    ext d
    simp only [Function.comp_apply,map_smul,smul_eq_mul,samples_apply,b]
    split <;> ring

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

def locLin (l ε : ℝ) (k : ℤ) : onArc l →ₗ[ℂ] ℂ where
  toFun f := (ε:ℂ) * avg m (f.val * χ k)
  map_add' f g := by simp only [Submodule.coe_add,add_mul,map_add,mul_add]
  map_smul' a f := by simp only [Submodule.coe_smul_of_tower,smul_mul_assoc,
    map_smul,RingHom.id_apply,smul_eq_mul]; ring

def locS (D : Set ℤ) (l : ℝ) : (onArc l) →ₗ[ℂ] SeqB := (samples D).comp (onArc l).subtype

theorem dual_seq {V : Type} [AddCommGroup V] [Module ℂ V] (S : V →ₗ[ℂ] SeqB)
    (L : V →ₗ[ℂ] ℂ) (h : ∀ v, ‖L v‖ ≤ ‖S v‖) :
    ∃ G : SeqB →L[ℂ] ℂ, ‖G‖ ≤ 1 ∧ ∀ v, G (S v) = L v :=
  dual_factor S L h

theorem factor_lift {D : Set ℤ} {l ε : ℝ} {k : ℤ}
    (h : ∀ f : onArc l, ‖locLin l ε k f‖ ≤ ‖locS D l f‖) :
    ∃ G : SeqB →L[ℂ] ℂ, ‖G‖ ≤ 1 ∧ ∀ f : onArc l, G (samples D f.val) =
      (ε:ℂ) * avg m (f.val * χ k) := by
  have hw := dual_seq (V := ↥(onArc l)) (locS D l) (locLin l ε k)
  specialize hw (by intro f; exact h f)
  obtain ⟨G,hg,he⟩ := hw
  exact ⟨G,hg,fun f => he f⟩

theorem factor_step {D : Set ℤ} {l ε : ℝ} {k : ℤ}
    (h : ∀ f : onArc l, ‖locLin l ε k f‖ ≤ ‖locS D l f‖) :
    ∃ b, SparseB D b ∧ ∀ f ∈ onArc l,
      HasSum (fun d => b d * avg m (f * χ d)) (((ε/4:ℝ):ℂ) * avg m (f * χ k)) := by
  obtain ⟨G,hg,he⟩ := factor_lift h
  obtain ⟨b,hb,he'⟩ := sparse_series D G hg
  refine ⟨b,hb,fun f hf => ?_⟩
  have hh : G (samples D f) = (ε:ℂ) * avg m (f * χ k) := he ⟨f,hf⟩
  have eq : G (samples D f) / 4 = ((ε/4:ℝ):ℂ) * avg m (f * χ k) := by
    rw [hh];push_cast;ring
  have hfinal := he' f
  rw [eq] at hfinal
  exact hfinal

theorem synthesis {D : Set ℤ} {l : ℝ} (hl : 0 < l) (hd : l < lowerDensity D) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℤ, ∃ b, SparseB D b ∧ ∀ f ∈ onArc l,
      HasSum (fun d => b d * avg m (f * χ d)) ((η:ℂ) * avg m (f * χ k)) := by
  obtain ⟨ε,hε,hs⟩ := sample_circle hl hd
  refine ⟨ε/4,by positivity,fun k => ?_⟩
  apply factor_step
  intro f
  · change ‖(ε:ℂ) * avg m (f.val * χ k)‖ ≤ ‖samples D f.val‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    apply hs f.val f.property _ (norm_nonneg _)
    intro d hd hn
    have hh := (samples D f.val).norm_coe_le_norm d
    rw [samples_apply,ite_eq_left ⟨hd,hn⟩] at hh
    exact hh

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

def wcorr (F : Finset ℕ) (z : ℕ → ℂ) (n : ℤ) : ℂ :=
  ∑ a ∈ F, ∑ b ∈ F, if (a:ℤ)-b = n then z a * conj (z b) else 0

theorem wcorr_moment (F : Finset ℕ) (z : ℕ → ℂ) (n : ℤ) :
    moment F z (χ (-n)) = (F.card:ℂ)⁻¹ * wcorr F z n := by
  rw [moment_char,sum_filter,sum_product]; rfl

theorem wcorr_congr {F : Finset ℕ} {z w : ℕ → ℂ} (h : ∀ a ∈ F, z a = w a) (n : ℤ) :
    wcorr F z n = wcorr F w n := by
  apply sum_congr rfl;intro a ha
  apply sum_congr rfl;intro b hb
  rw [h a ha,h b hb]

def crossTerm (n : ℤ) (z : ℕ → ℂ) (a b : ℕ) :=
  (if (a:ℤ)-b = n then z a * conj (z b) else 0) +
  (if (b:ℤ)-a = n then z b * conj (z a) else 0)

theorem wcorr_insert (F : Finset ℕ) (z : ℕ → ℂ) (a : ℕ) (ha : a ∉ F) (hz : z a ∈ phases)
    (n : ℤ) : wcorr (insert a F) z n = wcorr F z n + tick n 0 +
      ∑ b ∈ F, crossTerm n z a b := by
  have h : z a * conj (z a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phases_norm hz];simp
  simp only [wcorr,crossTerm,sum_insert ha,h,sub_self,sum_add_distrib,tick]
  ring

theorem cross_far {F : Finset ℕ} (z : ℕ → ℂ) {a R : ℕ} (ha : F.sup id + R < a)
    {n : ℤ} (hn : n.natAbs ≤ R) : ∑ b ∈ F, crossTerm n z a b = 0 := by
  apply sum_eq_zero
  intro b hb
  have h : b ≤ F.sup id := le_sup (f:=id) hb
  rw [crossTerm,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

def Fits (A : Set ℕ) (R N : ℕ) (v : ℤ → ℂ) :=
  ∃ F : Finset ℕ, ∃ z : ℕ → ℂ, F.card = N ∧ ↑F ⊆ A ∧ (∀ a ∈ F, z a ∈ phases) ∧
    ∀ n : ℤ, n.natAbs ≤ R → wcorr F z n = (N:ℂ) * tick n 0 + v n + conj (v (-n))

def spike (d : ℤ) (a : ℂ) (n : ℤ) := if d = n then a else 0

variable {A : Set ℕ} {R N : ℕ} {v : ℤ → ℂ}

theorem fits_empty (A : Set ℕ) (R : ℕ) : Fits A R 0 0 := by
  refine ⟨∅,fun _ => 1,by simp,by simp,by simp,?_⟩
  simp [wcorr]

theorem Fits.add_one (h : Fits A R N v) (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) :
    Fits A R (N+1) v := by
  obtain ⟨F,z,hc,hF,hz,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := hA (F.sup id + R)
  have hlt (i) (hi : i ∈ F) : i < a := by
    have h : i ≤ F.sup id := le_sup (f:=id) hi
    omega
  have haf : a ∉ F := fun h => (hlt _ h).false
  let w (i : ℕ) : ℂ := if i=a then 1 else z i
  have hw : w a ∈ phases := by simp [w,phases]
  have eq (i) (hi : i ∈ F) : w i = z i := ite_eq_right (hlt i hi).ne
  refine ⟨insert a F,w,by rw [card_insert_of_notMem haf,hc],?_,?_,?_⟩
  · simpa [Set.insert_subset_iff] using (show a ∈ A ∧ ↑F ⊆ A from ⟨ha,hF⟩)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact hw
    · rw [eq i hh];exact hz i hh
  · intro n hn
    rw [wcorr_insert F w a haf hw,cross_far w ha' hn,wcorr_congr eq,he n hn]
    push_cast;ring

theorem Fits.pad (h : Fits A R N v) (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) {M : ℕ} (hm : N ≤ M) :
    Fits A R M v := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.add_one hA

theorem Fits.add_pair (h : Fits A R N v) {d : ℤ} (hd : d ∈ D_A A) (h0 : d ≠ 0)
    {u : ℂ} (hu : u ∈ phases) : Fits A R (N+2) (v + spike d u) := by
  obtain ⟨F,z,hc,hF,hz,he⟩ := h
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := far_pair hd (F.sup id + R)
  have hlt (i) (hi : i ∈ F) : i < a ∧ i < b := by
    have h : i ≤ F.sup id := le_sup (f:=id) hi
    omega
  have hne : a ≠ b := by omega
  have hbf : b ∉ F := fun h => (hlt _ h).2.false
  have haf : a ∉ insert b F := by
    simp only [mem_insert,not_or];exact ⟨hne,fun h => (hlt _ h).1.false⟩
  let w (i : ℕ) : ℂ := if i=a then u else if i=b then 1 else z i
  have wa : w a = u := by simp [w]
  have wb : w b = 1 := by simp [w,Ne.symm hne]
  have hwa : w a ∈ phases := wa.symm ▸ hu
  have hwb : w b ∈ phases := by simp [wb,phases]
  have eq (i) (hi : i ∈ F) : w i = z i := by simp [w,(hlt i hi).1.ne,(hlt i hi).2.ne]
  refine ⟨insert a (insert b F),w,by rw [card_insert_of_notMem haf,card_insert_of_notMem hbf,hc],?_,?_,?_⟩
  · simpa [Set.insert_subset_iff] using (show a ∈ A ∧ b ∈ A ∧ ↑F ⊆ A from ⟨ha,hb,hF⟩)
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hh
    · exact hwa
    · exact hwb
    · rw [eq i hh];exact hz i hh
  · intro n hn
    rw [wcorr_insert _ w a haf hwa,sum_insert hbf,cross_far w ha' hn,
      wcorr_insert F w b hbf hwb,cross_far w hb' hn,wcorr_congr eq,he n hn]
    simp only [crossTerm,hab,show (b:ℤ)-a = n ↔ d = -n by omega,wa,wb,
      Pi.add_apply,spike,map_add,apply_ite (conj : ℂ →+* ℂ),map_one,map_zero,mul_one,one_mul]
    push_cast;ring

theorem Fits.repeat_pair (h : Fits A R N v) {d : ℤ} (hd : d ∈ D_A A) (h0 : d ≠ 0)
    {u : ℂ} (hu : u ∈ phases) (k : ℕ) :
    Fits A R (N+2*k) (v + spike d (k*u)) := by
  induction k with
  | zero =>
    simpa [show spike d 0 = 0 by ext;simp [spike]] using h
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    have e : v + spike d ((k.succ:ℂ)*u) = v + spike d (k*u) + spike d u := by
      ext n; simp only [Pi.add_apply,spike];split <;> push_cast <;> ring
    rw [e];exact ih.add_pair hd h0 hu

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

def quota (j : ℕ) (x : ℝ) : ℕ := ⌊(j:ℝ) * |x|⌋₊
def sgnC (x : ℝ) : ℂ := if x < 0 then -1 else 1
def slots (j : ℕ) (c : ℂ) := quota j c.re + quota j c.im
def quant (j : ℕ) (c : ℂ) : ℂ :=
  quota j c.re * sgnC c.re + quota j c.im * (sgnC c.im * Complex.I)

theorem quota_err (j : ℕ) (x : ℝ) :
    ‖(quota j x:ℂ) * sgnC x - (j:ℂ) * x‖ ≤ 1 := by
  have lo : (quota j x:ℝ) ≤ (j:ℝ)*|x| := Nat.floor_le (by positivity)
  have hi : (j:ℝ)*|x| < (quota j x:ℝ)+1 := Nat.lt_floor_add_one _
  unfold sgnC
  split
  · next hx =>
    rw [abs_of_neg hx] at lo hi
    rw [mul_neg_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_neg,
      ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr;constructor <;> linarith
  · next hx =>
    rw [abs_of_nonneg (not_lt.mp hx)] at lo hi
    rw [mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr;constructor <;> linarith

theorem quant_err (j : ℕ) (c : ℂ) : ‖quant j c - (j:ℂ)*c‖ ≤ 2 := by
  have e : quant j c - (j:ℂ)*c =
      (quota j c.re * sgnC c.re - (j:ℂ) * c.re) +
      (quota j c.im * sgnC c.im - (j:ℂ) * c.im) * Complex.I := by
    unfold quant
    conv => lhs; rhs; rhs; rw [← Complex.re_add_im c]
    ring
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith [quota_err j c.re,quota_err j c.im]

theorem slots_le (j : ℕ) (c : ℂ) : (slots j c:ℝ) ≤ j * (2*‖c‖) := by
  unfold slots
  push_cast
  apply (add_le_add (Nat.floor_le (by positivity : 0 ≤ (j:ℝ)*|c.re|))
    (Nat.floor_le (by positivity : 0 ≤ (j:ℝ)*|c.im|))).trans
  rw [← mul_add,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
    (by positivity)

variable {A : Set ℕ} {R N : ℕ} {v : ℤ → ℂ}

theorem Fits.coord (h : Fits A R N v) {d : ℤ} {c : ℂ}
    (hc : c ≠ 0 → d ∈ D_A A ∧ d ≠ 0) (j : ℕ) :
    Fits A R (N + 2*slots j c) (v + spike d (quant j c)) := by
  by_cases hx : c = 0
  · subst c
    have hh : spike d (quant j 0) = 0 := by funext n;simp [spike,quant,quota]
    simpa [hh,slots,quota] using h
  obtain ⟨hd,h0⟩ := hc hx
  have hr : sgnC c.re ∈ phases := by unfold sgnC;split <;> simp [phases]
  have hi : sgnC c.im * Complex.I ∈ phases := by unfold sgnC;split <;> simp [phases]
  have hh := ((h.repeat_pair hd h0 hr (quota j c.re)).repeat_pair hd h0 hi (quota j c.im))
  have e (a b : ℂ) : spike d (a+b) = spike d a + spike d b := by
    funext n;simp [spike];split <;> simp
  rw [slots,Nat.mul_add,← add_assoc,quant,e,← add_assoc]
  exact hh

def coeffs (F : Finset ℤ) (j : ℕ) (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n ∈ F then quant j (b n) else 0

theorem fits_fin {b : ℤ → ℂ} (hb : SparseB (D_A A) b) (j R : ℕ) (F : Finset ℤ) :
    Fits A R (2*∑ d ∈ F, slots j (b d)) (coeffs F j b) := by
  induction F using Finset.induction_on with
  | empty =>
    simpa [show coeffs ∅ j b = 0 by funext n;simp [coeffs]] using fits_empty A R
  | @insert d F hd ih =>
    have he : coeffs (insert d F) j b = coeffs F j b + spike d (quant j (b d)) := by
      funext n
      by_cases h : n = d
      · subst n;simp [coeffs,spike,hd]
      · simp [coeffs,spike,h,Ne.symm h]
    rw [he,sum_insert hd,add_comm,Nat.mul_add]
    exact ih.coord (hb.1 d) j

theorem fits_all {b : ℤ → ℂ} (hb : SparseB (D_A A) b)
    (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) (j R : ℕ) (F : Finset ℤ) :
    Fits A R (2*j) (coeffs F j b) := by
  apply (fits_fin hb j R F).pad hA
  apply Nat.mul_le_mul_left
  have h : (∑ d ∈ F, slots j (b d) : ℕ) ≤ (j:ℝ) := by
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun d _ => slots_le j (b d))).trans
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (by linarith [hb.2 F])
  exact_mod_cast h

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

def actual (b : ℤ → ℂ) (j : ℕ) := coeffs (Icc (-(j:ℤ)) (j:ℤ)) (j+1) b

theorem tend_actual (b : ℤ → ℂ) (n : ℤ) :
    Tendsto (fun j : ℕ => actual b j n / ((j:ℂ)+1)) atTop (𝓝 (b n)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun j : ℕ => (2:ℝ) / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one : ∀ i : ℕ, (i:ℝ) ≤ i+1) tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop n.natAbs] with j hj
  have h0 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : j+1 ≠ 0)
  have hn : n ∈ Icc (-(j:ℤ)) (j:ℤ) := by rw [mem_Icc];omega
  have he := quant_err (j+1) (b n)
  rw [Nat.cast_add,Nat.cast_one] at he
  change ‖actual b j n / _ - b n‖ ≤ _
  rw [actual,coeffs,ite_eq_left hn,div_sub' h0,norm_div]
  have hnorm : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact he

theorem moments_limit {A : Set ℕ} {b : ℤ → ℂ} (hb : SparseB (D_A A) b)
    (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) :
    ∃ (F : ℕ → Finset ℕ) (z : ℕ → ℕ → ℂ),
      (∀ j, (F j).Nonempty ∧ ↑(F j) ⊆ A ∧ ∀ a ∈ F j, z j a ∈ phases) ∧
      Tendsto (fun j => (F j).card) atTop atTop ∧
      (∀ j, moment (F j) (z j) (χ (-0)) = 1) ∧
      ∀ n : ℤ, Tendsto (fun j => moment (F j) (z j) (χ (-n))) atTop
        (𝓝 (tick n 0 + (b n + conj (b (-n))) / 2)) := by
  have hx (j : ℕ) := fits_all hb hA (j+1) j (Icc (-(j:ℤ)) (j:ℤ))
  unfold Fits at hx
  choose F z hc hs hp he using hx
  have hh (n : ℤ) (j : ℕ) (hn : n.natAbs ≤ j) :
      moment (F j) (z j) (χ (-n)) = tick n 0 +
        (actual b j n / ((j:ℂ)+1) + conj (actual b j (-n) / ((j:ℂ)+1))) / 2 := by
    have h0 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : j+1 ≠ 0)
    rw [wcorr_moment,he j n hn,hc, map_div₀,map_add,map_natCast,map_one]
    unfold actual
    push_cast
    field_simp;ring
  refine ⟨F,z,fun j => ⟨card_pos.mp (by rw [hc];omega),hs j,hp j⟩,?_,?_,?_⟩
  · exact tendsto_atTop_mono (fun j => by rw [hc];change j ≤ _;omega) tendsto_id
  · have h0 : b 0 = 0 := by by_contra h;exact (hb.1 0 h).2 rfl
    intro j; rw [hh 0 j (by simp)]
    simp [actual,coeffs,quant,quota,h0,tick]
  · intro n
    have ht := tendsto_const_nhds (x:=tick n 0) |>.add
      (((tend_actual b n).add (continuous_star.continuousAt.tendsto.comp
        (tend_actual b (-n)))).div_const (2:ℂ))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop n.natAbs] with j hj
    exact (hh n j hj).symm

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

def law (g : T → ℝ) : Measure T := m.withDensity (fun x => ENNReal.ofReal (g x))

theorem law_int {g : T → ℝ} (hc : Continuous g) (hp : ∀ x, 0 ≤ g x) (f : Cx) :
    (∫ x, f x ∂law g) = ∫ x, (g x : ℂ) * f x ∂m := by
  rw [law,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hp x),Complex.real_smul]

theorem law_prob {g : T → ℝ} (hc : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (he : (∫ x, χ (-0) x ∂law g) = 1) : IsProbabilityMeasure (law g) := by
  constructor
  have hi := hc.integrable_of_hasCompactSupport (μ:=m) (HasCompactSupport.of_compactSpace _)
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all m hp)]
  rw [law_int hc hp] at he
  simp [χ] at he
  have h : (∫ x, g x ∂m) = 1 := by exact_mod_cast he
  simp [h]

def amp (F : Finset ℕ) (z : ℕ → ℂ) (x : T) := ∑ a ∈ F, z a * χ a x
def energy (F : Finset ℕ) (z : ℕ → ℂ) (x : T) : ℝ := (F.card : ℝ)⁻¹ * ‖amp F z x‖^2

theorem energy_pos (F : Finset ℕ) (z : ℕ → ℂ) (x : T) : 0 ≤ energy F z x := by
  unfold energy;positivity

theorem energy_cont (F : Finset ℕ) (z : ℕ → ℂ) : Continuous (energy F z) := by
  have h : Continuous (amp F z) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (χ a).continuous)
  exact continuous_const.mul (h.norm.pow 2)

theorem energy_int (F : Finset ℕ) (z : ℕ → ℂ) (f : Cx) :
    (∫ x, f x ∂law (energy F z)) = moment F z f := by
  rw [law_int (energy_cont ..) (energy_pos _ _),moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h : power F z x = amp F z x * conj (amp F z x) := rfl
  rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [energy,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem weak_fourier {μ : Measure T} [IsProbabilityMeasure μ] (ν : ℕ → Measure T)
    [∀ j, IsProbabilityMeasure (ν j)]
    (he : ∀ n : ℤ, Tendsto (fun j => avg (ν j) (χ (-n))) atTop (𝓝 (avg μ (χ (-n)))))
    (g : Cx) : Tendsto (fun j => avg (ν j) g) atTop (𝓝 (avg μ g)) := by
  have he' (p : Cx) (hp : p ∈ Submodule.span ℂ (Set.range χ)) :
      Tendsto (fun j => avg (ν j) p) atTop (𝓝 (avg μ p)) := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      simpa only [neg_neg] using he (-n)
    | zero => simp
    | add x y _ _ ha hb => simpa only [map_add] using ha.add hb
    | smul a x _ ha => simpa only [map_smul,smul_eq_mul] using ha.const_mul a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < ε/3 := by positivity
  obtain ⟨p,hp,hsmall⟩ := approx g ht
  filter_upwards [Metric.tendsto_nhds.mp (he' p hp) _ ht] with j hj
  have h₁ := avg_le (ν j) (g-p)
  have h₂ := avg_le μ (g-p)
  rw [map_sub,← dist_eq_norm] at h₁
  rw [map_sub,← dist_eq_norm,dist_comm] at h₂
  exact (dist_triangle4 _ (avg (ν j) p) (avg μ p) _).trans_lt (by linarith)

theorem via_moments {A : Set ℕ} {b : ℤ → ℂ} (hb : SparseB (D_A A) b)
    (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) {μ : Measure T} [IsProbabilityMeasure μ]
    (he : ∀ n : ℤ, (∫ x, χ (-n) x ∂μ) = tick n 0 + (b n + conj (b (-n))) / 2) :
    Realized A μ := by
  obtain ⟨F,z,hf,ht,hz,hn⟩ := moments_limit hb hA
  refine ⟨inferInstance,F,z,hf,ht,fun g => ?_⟩
  let ν (j : ℕ) := law (energy (F j) (z j))
  have hp (j) : IsProbabilityMeasure (ν j) :=
    law_prob (energy_cont ..) (energy_pos _ _) ((energy_int ..).trans (hz j))
  have hc (n : ℤ) : Tendsto (fun j => avg (ν j) (χ (-n))) atTop (𝓝 (avg μ (χ (-n)))) := by
    change Tendsto (fun j => ∫ x, χ (-n) x ∂law (energy (F j) (z j))) atTop (𝓝 (∫ x, χ (-n) x ∂μ))
    simp_rw [energy_int,he];exact hn n
  apply (weak_fourier ν hc g).congr'
  exact Eventually.of_forall (fun _ => energy_int ..)

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

variable {D : Set ℤ} {b : ℤ → ℂ}

def wave (b : ℤ → ℂ) : Cx := ∑' d : ℤ, b d • χ d

theorem wave_sum (hb : SparseB D b) :
    HasSum (fun d : ℤ => b d • χ d) (wave b) ∧ ‖wave b‖ ≤ 1 := by
  have h : ∀ F : Finset ℤ, ∑ d ∈ F, ‖b d • χ d‖ ≤ 1 := by
    intro F
    apply le_trans _ ((hb.2 F).trans (by norm_num : (1:ℝ)/4 ≤ 1))
    apply sum_le_sum
    intro d _
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (χnorm d x).le
  have he : Summable (fun d => ‖b d • χ d‖) := summable_of_sum_le (fun i => norm_nonneg _) h
  exact ⟨he.of_norm.hasSum,(norm_tsum_le_tsum_norm he).trans
    (Real.tsum_le_of_sum_le (fun i => norm_nonneg _) h)⟩

def weigh (f : Cx) : Cx →L[ℂ] ℂ :=
  ((avg m).comp (LinearMap.mulLeft ℂ f)).mkContinuous ‖f‖
    (fun g => (avg_le m (f*g)).trans (norm_mul_le ..))

theorem wave_integral (hb : SparseB D b) (f : Cx) :
    HasSum (fun d => b d * avg m (f * χ d)) (avg m (f * wave b)) := by
  have h := (wave_sum hb).1.map (weigh f) (weigh f).continuous
  simp only [Function.comp_def,map_smul,smul_eq_mul] at h
  exact h

theorem wave_char (hb : SparseB D b) (n : ℤ) : avg m (χ (-n) * wave b) = b n := by
  apply (wave_integral hb (χ (-n))).unique
  have h (d : ℤ) : avg m (χ (-n) * χ d) = if d = n then 1 else 0 := by
    rw [shift_char]
    change (∫ x, χ (-(n-d)) x ∂m) = _
    rw [m_char]
    simp [sub_eq_zero,eq_comm]
  simp_rw [h,mul_ite,mul_one,mul_zero]
  have h' : (fun d => if d = n then b d else 0) = (fun d => if n = d then b n else 0) := by
    funext d
    by_cases hd : d = n
    · subst d;rfl
    · simp [hd,Ne.symm hd]
  rw [h'];exact hasSum_ite_eq' n (b n)

theorem wave_zero (hb : SparseB D b) : b 0 = 0 := by
  by_contra h;exact (hb.1 0 h).2 rfl

def densityW (f : Cx) (x : T) := 1 + (f x).re

theorem densityW_cont (f : Cx) : Continuous (densityW f) :=
  continuous_const.add (Complex.continuous_re.comp f.continuous)

theorem densityW_pos {f : Cx} (h : ‖f‖ ≤ 1) (x : T) : 0 ≤ densityW f x := by
  have ha := (Complex.abs_re_le_norm (f x)).trans ((f.norm_coe_le_norm x).trans h)
  unfold densityW
  linarith [neg_le_abs (f x).re]

def waveLaw (b : ℤ → ℂ) := law (densityW (wave b))

theorem wave_law (hb : SparseB D b) (f : Cx) :
    (∫ x, f x ∂waveLaw b) =
    avg m f + (avg m (f * wave b) + avg m (f * star (wave b))) / 2 := by
  rw [waveLaw,law_int (densityW_cont _) (densityW_pos (wave_sum hb).2)]
  have he : (fun x => (densityW (wave b) x:ℂ) * f x) =
      ⇑(f + (2:ℂ)⁻¹ • (f * wave b + f * star (wave b))) := by
    funext x
    simp only [densityW,Complex.ofReal_add,Complex.ofReal_one,Complex.re_eq_add_conj,
      ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.star_apply,smul_eq_mul,Complex.star_def]
    ring
  rw [he]
  change avg m (_ + _) = _
  rw [map_add,map_smul,map_add,smul_eq_mul];ring

theorem wave_law_char (hb : SparseB D b) (n : ℤ) :
    (∫ x, χ (-n) x ∂waveLaw b) = tick n 0 + (b n + conj (b (-n))) / 2 := by
  have he : avg m (χ (-n) * star (wave b)) = conj (avg m (χ (- -n) * wave b)) := by
    change (∫ x, (χ (-n) * star (wave b)) x ∂m) = conj (∫ x, (χ (- -n) * wave b) x ∂m)
    rw [← integral_conj]
    simp only [neg_neg,ContinuousMap.mul_apply,ContinuousMap.star_apply,
      χ,fourier_neg,map_mul,Complex.star_def]
  rw [wave_law hb,he,wave_char hb,wave_char hb]
  congr 1
  exact (m_char _).trans (by simp [tick,eq_comm])

theorem wave_realized {A : Set ℕ} (hb : SparseB (D_A A) b)
    (hA : ∀ B : ℕ, ∃ a ∈ A, B < a) : Realized A (waveLaw b) := by
  have hp : IsProbabilityMeasure (waveLaw b) := by
    apply law_prob (densityW_cont _) (densityW_pos (wave_sum hb).2)
    exact (wave_law_char hb 0).trans (by simp [tick,wave_zero hb])
  exact via_moments hb hA (wave_law_char hb)

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

variable {D : Set ℤ} {b : ℤ → ℂ}

def rotateB (b : ℤ → ℂ) (d : ℤ) := -Complex.I * b d

theorem rotate_sparse (hb : SparseB D b) : SparseB D (rotateB b) := by
  constructor
  · intro d hd
    apply hb.1
    intro he
    exact hd (by simp [rotateB,he])
  · intro F; simpa [rotateB,norm_mul] using hb.2 F

theorem rotate_wave (hb : SparseB D b) : wave (rotateB b) = -Complex.I • wave b := by
  apply (wave_sum (rotate_sparse hb)).1.unique
  simpa only [rotateB,mul_smul] using (wave_sum hb).1.const_smul (-Complex.I)

theorem delta_wave (hb : SparseB D b)
    [IsProbabilityMeasure (waveLaw b)] [IsProbabilityMeasure (waveLaw (rotateB b))]
    (f : Cx) : delta (waveLaw b) (waveLaw (rotateB b)) f = avg m (f * wave b) := by
  change ((∫ x, f x ∂waveLaw b) - avg m f) +
    Complex.I * ((∫ x, f x ∂waveLaw (rotateB b)) - avg m f) = _
  rw [wave_law hb,wave_law (rotate_sparse hb),rotate_wave hb,
    star_smul,Complex.star_def,map_neg,Complex.conj_I,neg_neg,
    mul_smul_comm,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  generalize avg m (f * wave b) = x
  generalize avg m (f * star (wave b)) = y
  linear_combination ((y-x)/2) * Complex.I_sq

theorem common_law {ι : Type*} (A : ι → Set ℕ)
    (hd : 0 < lowerDensity (⋂ i, D_A (A i)))
    (hb : SparseB (⋂ i, D_A (A i)) b) :
    IsProbabilityMeasure (waveLaw b) ∧ ∀ i, Realized (A i) (waveLaw b) := by
  constructor
  · apply law_prob (densityW_cont _) (densityW_pos (wave_sum hb).2)
    exact (wave_law_char hb 0).trans (by simp [tick,wave_zero hb])
  intro i
  have hs : SparseB (D_A (A i)) b :=
    ⟨fun d he => ⟨Set.mem_iInter.mp (hb.1 d he).1 i,(hb.1 d he).2⟩,hb.2⟩
  apply wave_realized hs
  intro B
  obtain ⟨l,hl,hℓ⟩ := exists_between hd
  obtain ⟨_,_,hf⟩ := sample_unit hl hℓ
  obtain ⟨d,hD,_⟩ := hf (fun _ => 1) 0 analyticOnNhd_const (by norm_num)
    (fun z => by rw [norm_one];exact Real.one_le_exp (by positivity))
  obtain ⟨a,_,ha,_,_,ha',_⟩ := far_pair (Set.mem_iInter.mp hD i) B
  exact ⟨a,ha,ha'⟩

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

theorem window_lower {ι : Type*} (A : ι → Set ℕ) {l : ℝ}
    (hl : 0 < l) (hd : l < lowerDensity (⋂ i, D_A (A i))) :
    Window (fun μ => ∀ i, Realized (A i) μ) 0 l := by
  obtain ⟨η,hη,h⟩ := synthesis hl hd
  refine ⟨η,hη,fun k => ?_⟩
  obtain ⟨b,hb,he⟩ := h k
  obtain ⟨hm,hμ⟩ := common_law A (hl.trans hd) hb
  obtain ⟨hn,hν⟩ := common_law A (hl.trans hd) (rotate_sparse hb)
  refine ⟨waveLaw b,waveLaw (rotateB b),hm,hn,hμ,hν,fun f hf => ?_⟩
  exact (delta_wave hb f).trans ((wave_integral hb f).unique (he f hf))

theorem density_le_one (D : Set ℤ) : lowerDensity D ≤ 1 := by
  apply csSup_le
  · exact ⟨0,1,one_pos,fun _ => by simp⟩
  rintro b ⟨N,hN,hb⟩
  have h : boxCount D 0 N ≤ N := by
    classical
    unfold boxCount
    apply (card_filter_le _ _).trans
    simp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
  rw [one_mul]
  exact (hb 0).trans (by exact_mod_cast h)

theorem width_lower {ι : Type*} (A : ι → Set ℕ) :
    lowerDensity (⋂ i, D_A (A i)) ≤ width (fun μ => ∀ i, Realized (A i) μ) := by
  let P := fun μ => ∀ i, Realized (A i) μ
  have hb : BddAbove (insert (0:ℝ) {l | 0 < l ∧ l ≤ 1 ∧ ∃ c, Window P c l}) := by
    refine ⟨1,?_⟩
    rintro l (h|h)
    · exact h.le.trans zero_le_one
    · exact h.2.1
  apply le_of_forall_lt
  intro x hx
  obtain ⟨l,hxl,hl⟩ := exists_between hx
  apply lt_of_lt_of_le hxl
  by_cases h0 : 0 < l
  · exact le_csSup hb (Set.mem_insert_of_mem _ ⟨h0,hl.le.trans (density_le_one _),0,
      window_lower A h0 hl⟩)
  · exact (not_lt.mp h0).trans (le_csSup hb (Set.mem_insert _ _))

/-- 任意一族集合可共同实现的弧长上确界等于其重复差集交的下 Banach 密度。 -/
theorem width_eq {ι : Type*} (A : ι → Set ℕ) :
    width (fun μ => ∀ i, Realized (A i) μ) = lowerDensity (⋂ i, D_A (A i)) :=
  le_antisymm (width_upper A) (width_lower A)

theorem width_single (A : Set ℕ) : width (Realized A) = lowerDensity (D_A A) := by
  simpa [Set.iInter_const] using width_eq (fun _ : Unit => A)

theorem density_positive_iff (D : Set ℤ) : 0 < lowerDensity D ↔ HasBoundedGaps D := by
  classical
  constructor
  · intro h
    obtain ⟨b,⟨N,hN,hb⟩,h0⟩ := exists_lt_of_lt_csSup
      (show {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b*N ≤ (boxCount D z N:ℝ)}.Nonempty from
        ⟨0,1,one_pos,fun _ => by simp⟩) h
    refine ⟨N,hN,fun z => ?_⟩
    have hp : (0:ℝ) < boxCount D z N := lt_of_lt_of_le (by positivity) (hb z)
    have hc : 0 < boxCount D z N := by exact_mod_cast hp
    obtain ⟨d,hd⟩ := card_pos.mp hc
    exact ⟨d,(mem_filter.mp hd).2,mem_Ico.mp (mem_filter.mp hd).1⟩
  · rintro ⟨N,hN,h⟩
    apply lt_of_lt_of_le (show (0:ℝ) < 1/N by positivity)
    apply density_ge hN
    intro z
    rw [div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
    obtain ⟨d,hd,he⟩ := h z
    have hc : 1 ≤ boxCount D z N := card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_Ico.mpr he,hd⟩⟩
    exact_mod_cast hc

theorem waves_iff_joint {ι : Type*} (A : ι → Set ℕ) :
    LocalWaves (fun μ => ∀ i, Realized (A i) μ) ↔ HasBoundedGaps (⋂ i, D_A (A i)) := by
  refine ⟨erdos_332_joint A,fun h => ?_⟩
  obtain ⟨l,hl,hd⟩ := exists_between ((density_positive_iff _).mpr h)
  obtain ⟨η,hη,he⟩ := window_lower A hl hd
  exact ⟨ball 0 (l/2),η,isOpen_ball,⟨0,mem_ball_self (half_pos hl)⟩,hη,he⟩

/-- 用局部波实现条件填写第 332 题的答案，并证明逆向也成立。 -/
theorem literal_complete (A : Set ℕ) : answer A ↔ target A := by
  change LocalWaves (Realized A) ↔ HasBoundedGaps (D_A A)
  simpa [Set.iInter_const] using waves_iff_joint (fun _ : Unit => A)

theorem erdos_332_exact (A : Set ℕ) :
    (answer A ↔ HasBoundedGaps (D_A A)) ∧
    (answer A ↔ 0 < width (Realized A)) ∧
    width (Realized A) = lowerDensity (D_A A) := by
  refine ⟨literal_complete A,?_,width_single A⟩
  rw [width_single,density_positive_iff];exact literal_complete A

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

theorem tile_density {D : Set ℤ} {b : ℝ} {N : ℕ} (hN : 0 < N) (hb : 0 ≤ b)
    (h : ∀ z : ℤ, b * N ≤ (boxCount D z N : ℝ)) (n : ℕ) (z : ℤ) :
    b * n ≤ (boxCount D z n:ℝ) + b * N := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hn : n < N
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) hb).trans
        (le_add_of_nonneg_left (by positivity))
    have he : n = N + (n-N) := by omega
    have ht := ih (n-N) (by omega) (z+N)
    have he' : (n:ℝ) = N + ((n-N:ℕ):ℝ) := by exact_mod_cast he
    have hc := box_add D z N (n-N)
    rw [← he] at hc
    rw [hc,Nat.cast_add,he',mul_add]
    linarith [h z]

/-- 最稀长度 n 的整数窗口中所占的比例。 -/
def minRate (D : Set ℤ) (n : ℕ) := ⨅ z : ℤ, (boxCount D z n:ℝ) / n

theorem lower_density_limit (D : Set ℤ) :
    Tendsto (minRate D) atTop (𝓝 (lowerDensity D)) := by
  have hmin (n : ℕ) (z : ℤ) : minRate D n ≤ (boxCount D z n:ℝ)/n :=
    ciInf_le (by
      refine ⟨0,?_⟩
      rintro _ ⟨y,rfl⟩;positivity) z
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall (fun n => ha0.trans_le (le_ciInf (fun z => by positivity)))
    obtain ⟨b,⟨N,hN,hb⟩,hab⟩ := exists_lt_of_lt_csSup
      (show {b : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ z : ℤ, b*N ≤ (boxCount D z N:ℝ)}.Nonempty from
        ⟨0,1,one_pos,fun _ => by simp⟩) ha
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    obtain ⟨M,hM⟩ := exists_nat_gt (b*N/(b-c))
    filter_upwards [eventually_gt_atTop M] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply hac.trans_le
    apply le_ciInf
    intro z
    apply (le_div_iff₀ hn0).mpr
    have h1 := (div_lt_iff₀ (sub_pos.mpr hcb)).mp
      (hM.trans (by exact_mod_cast hn : (M:ℝ) < n))
    nlinarith only [h1,tile_density hN ((not_lt.mp ha0).trans hab.le) hb n z]
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply lt_of_le_of_lt _ ha
    exact density_ge hn fun z => (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (hmin n z)

/-- 直接用最稀窗口计数的极限表示精确弧长。 -/
theorem width_limit {ι : Type*} (A : ι → Set ℕ) :
    Tendsto (fun n : ℕ => ⨅ z : ℤ, (boxCount (⋂ i, D_A (A i)) z n:ℝ) / n)
      atTop (𝓝 (width (fun μ => ∀ i, Realized (A i) μ))) := by
  rw [width_eq]
  exact lower_density_limit _

end Waves332

open MeasureTheory Filter Topology Metric Finset
open scoped ComplexConjugate
namespace Waves332

/- 统一结论。倒数和只计算正整数差，局部增长条件要求每个长度在任意远处实现。 -/
open Classical in
theorem complete_332 :
    (∀ A : Set ℕ, (LocalWaves (Realized A) ↔ target A) ∧
      width (Realized A) = lowerDensity (problemSet A)) ∧
    (∀ h : ℕ → ℝ, (∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) →
      ((∀ A : Set ℕ, (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n:ℝ)) →
        ¬ Summable (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0)) ↔
      ¬ Summable (fun j : ℕ => sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))))) := by
  refine ⟨fun A => ⟨literal_complete A,width_single A⟩,fun h hh => ?_⟩
  have he (A : Set ℕ) :
      (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0) =
      (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0) := by
    funext d
    rcases Nat.eq_zero_or_pos d with h0|h0
    · subst d;simp
    · simp [h0,match_original]
  simp_rw [he]
  exact reciprocal_exact h hh

end Waves332

end WaveAppendix
