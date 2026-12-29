module

public import Predecessors.HughesDefs
public import Predecessors.HughesMoment2
public import Predecessors.HughesRoot2
public import Predecessors.HughesRoot4

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 EngineG
section
/-!
# Target G of EngineDet: the per-list moment bound (the paper line 1008)

the paper (sha256 306c6a03fb491f70...). `EngineDefs` is this stage's frozen file of binding
definitions; it imports Core's `RegDefs` byte for byte (sha256 cb2fcd4e...). The objects
used here, all from those two files and none redefined:
* `Reg.Setup`, `State`, `grp`, `pos`, `Omega`, `PiOm`, `C`, `Aom`, `moment`, `RegBasis`, `bA`, `bu`,
 `PiB`, `MB`, `nu`, `IsG`, `LinesAgree`, `JoinedSupport`, `normSq`, `IsBound` (RegDefs);
* `uG D G` = the term of `bu` with list `G` (line 958: "u_G is the term of u with list G"),
 `uomG D ω G` = the term of `u_ω` (line 669) with list `G`, and
 `momentG D AAA R G = (card Ω)⁻¹ ∑_ω ⟨u_ω^{(G)}, (A_ω A_ω^*)^R u_ω^{(G)}⟩`, the per-list `M_R^{(G)}`
 (lines 958 and (eq:modelpath), line 979) (EngineDefs).

Statements, three small setups (`k0`, `noList`, `three`), one matrix (`Aoff`), one list (`G01`) and
closed pins only; no proofs.
-/

namespace EngineG

open Reg Matrix Engine

/-! ### Small setups for the pins -/

/-- The edge `K = 0`: no band, hence no site (`band : S → Fin 0`), one position. The only `G` is
`∅`, which meets each of the zero bands in `J + 1` sites, so it is a list. -/
def k0 : Setup where
  K := 0
  J := 0
  S := Fin 0
  band := fun p => p.elim0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ p => p.elim0
  V := fun i => i.elim0

/-- The edge of an empty filter: one band with one site and `J + 1 = 2`, so no `G` is a list. -/
def noList : Setup where
  K := 1
  J := 1
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- The non-vacuity setup: `K = 1`, `J = 1`, three sites in the one band, one line at each site,
one position (the root), `V = 3`. So the lists are the three 2-subsets, any two distinct lists are
joined, `|Ω| = 1`, `ν(p) = (3 * 1)⁻¹` sums to `1` over the band, and `C ^ 2 = (3 ^ 2)⁻¹ * 2! = 2/9`. -/
def three : Setup where
  K := 1
  J := 1
  S := Fin 3
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 3

/-- `AAA = 1` off the diagonal and `0` on it, on the three states of `three`. -/
def Aoff : Matrix (State three) (State three) ℂ := fun s t => if s = t then 0 else 1

/-- The list `{0, 1}` of `three`. -/
def G01 : Finset three.S := ({0, 1} : Finset (Fin 3))

/-! ### Pins -/

/-- Closed pins for the edges of `G`.
* (i) A set `G` that is not a list (`¬ IsG D G`; no state has it): `u_G = 0`, `u_ω^{(G)} = 0` for
 every `ω`, and `M_R^{(G)} = 0` for every `AAA` and `R`, so both sides of (a) are `0`.
* (ii) `R = 0`: `(A_ω A_ω^*)^0 = 1`, so `M_0^{(G)}` is the average of `⟨u_ω^{(G)}, u_ω^{(G)}⟩`, for
 every `AAA`.
* (iii) `K = 0` (`k0`): the filter of lists is `{∅}`, `u_∅ = bu` and `M_R^{(∅)} = M_R` for all `AAA`
 and `R`.
* (iv) Empty filter (`noList`): no `G` is a list, so the sum in (c) is empty.
* (v) Values on `three`: `|Ω| = 1`, `C ^ 2 = 2/9`, three lists, and `M_1^{(G01)} = 4/9` for
 `AAA = i • Aoff` (`C ^ 2 * ∑_t |AAA(s,t)|^2 = 2/9 * 2`; the conjugate transpose: `A A^T` would give
 `-4/9`). -/
def GPins : Prop :=
  (∀ (D : Setup) (G : Finset D.S), ¬ IsG D G →
      uG D G = 0 ∧ (∀ ω : Omega D, uomG D ω G = 0) ∧
      ∀ (AAA : Matrix (State D) (State D) ℂ) (R : ℕ), momentG D AAA R G = 0) ∧
  (∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (G : Finset D.S),
      momentG D AAA 0 G =
        (Fintype.card (Omega D) : ℂ)⁻¹ * ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ uomG D ω G) ∧
  Finset.univ.filter (IsG k0) = {∅} ∧ uG k0 ∅ = bu k0 ∧
  (∀ (AAA : Matrix (State k0) (State k0) ℂ) (R : ℕ), momentG k0 AAA R ∅ = moment k0 AAA R) ∧
  Finset.univ.filter (IsG noList) = ∅ ∧
  Fintype.card (Omega three) = 1 ∧ C three ^ 2 = 2 / 9 ∧
  (Finset.univ.filter (IsG three)).card = 3 ∧
  momentG three (Complex.I • Aoff) 1 G01 = 4 / 9

/-! ### Target G -/

/-- **G** (line 1008, with `M_R^{(G)}` and `u_G` as at line 958). For every setup `D`:
the pin `∑_{G list} u_G = bu` (line 958, `u = ∑_G u_G`); and for every `AAA` with the hypotheses of
Core's `Reg.Root` (`LinesAgree`, line 701; `JoinedSupport`, line 665; `V_i ≥ 0` and
`∑_{p ∈ P_i} ν_i(p) ≤ 1`, line 640), every `R : ℕ` and every family `c_{St,I}` of bounds of
`M_B^{St,I}` at `B = K R` ((eq:B), line 715; (eq:liftnorm), line 729):
* (a) for every `G : Finset D.S`, `M_R^{(G)} = ⟨u_G, (A A^*)^R u_G⟩` (the per-list vacuum identity);
* (b) for every `G`, `M_R^{(G)}` is a nonnegative real;
* (c) `∑_{G list} Re M_R^{(G)} ≤ (∑_{St,I} c_{St,I})^{2R}` (line 1008: `M_R^{(G)} ≤ ‖u_G‖² ‖Π_B A Π_B‖^{2R}`,
 `∑_G ‖u_G‖² = ‖u‖² ≤ 1`, and (eq:submult), (eq:liftnorm)).
The bound variable `G` of (a), (b), (c) and of the pin ranges over `Finset D.S`; in the sums it
ranges over the lists (`IsG D G`, line 655). -/
def G : Prop :=
  ∀ D : Setup,
    (∑ G ∈ Finset.univ.filter (IsG D), uG D G) = bu D ∧
    ∀ (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA → JoinedSupport D AAA →
      (∀ i, 0 ≤ D.V i) →
      (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) →
      ∀ (R : ℕ) (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ),
        (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) →
        (∀ G : Finset D.S,
            momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)) ∧
        (∀ G : Finset D.S, (momentG D AAA R G).im = 0 ∧ 0 ≤ (momentG D AAA R G).re) ∧
        (∑ G ∈ Finset.univ.filter (IsG D), (momentG D AAA R G).re) ≤ (∑ St, ∑ I, c St I) ^ (2 * R)

/-- **GNonVac**: a setup in the paper's ranges (`K ≥ 1`, `J ≥ 1`, `V_i > 0`, line 640) and data
satisfying every hypothesis of `G`, with `R ≥ 1`, and a list `G` with `M_R^{(G)} ≠ 0`. -/
def GNonVac : Prop :=
  ∃ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (R : ℕ)
    (c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ) (G : Finset D.S),
    1 ≤ D.K ∧ 1 ≤ D.J ∧ (∀ i, 0 < D.V i) ∧
    LinesAgree D AAA ∧ JoinedSupport D AAA ∧ (∀ i, 0 ≤ D.V i) ∧
    (∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), nu D p ≤ 1) ∧
    1 ≤ R ∧ (∀ St I, IsBound (MB D AAA St I (D.K * R)) (c St I)) ∧
    IsG D G ∧ momentG D AAA R G ≠ 0

end EngineG
end


-- 原模块 EngineGParts
section
/-!
# Pieces of target G (EngineDet), for a proof of `EngineG.G` through `pg lean --uses`

Each piece is a separately frozen lemma. None is a target; together with Core's
`Reg.LiftNorm` (RegChain.lean) and `Reg.VacuumNorm` (RegVacuum.lean), re-filed byte for byte, they
give `EngineG.G`. Statements only; no proofs.
-/

namespace EngineGParts

open Reg Matrix Engine

/-- **VacG**, the per-list vacuum identity (lem:vacuum, lines 696-704, per list as used at line 979,
"as in Lemma lem:vacuum"): under `LinesAgree` (line 701) alone, for every `R` and every
`G : Finset D.S` (a list or not), `M_R^{(G)} = ⟨u_G, (A A^*)^R u_G⟩`. -/
def VacG : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), LinesAgree D AAA →
    ∀ (R : ℕ) (G : Finset D.S),
      momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)

/-- **SectorG** (line 1008, "the start vector lies in the sector `E = ∅`"): `Π_0 u_G = u_G` for
every setup and every `G`. -/
def SectorG : Prop :=
  ∀ (D : Setup) (G : Finset D.S), PiB D 0 *ᵥ uG D G = uG D G

/-- **SplitG** (line 1008, `∑_G ‖u_G‖² = ‖u‖²`): the vectors of the lists add up to `bu`, and so do
their squared norms. -/
def SplitG : Prop :=
  ∀ D : Setup,
    (∑ G ∈ Finset.univ.filter (IsG D), uG D G) = bu D ∧
    (∑ G ∈ Finset.univ.filter (IsG D), normSq (uG D G)) = normSq (bu D)

/-- **SubmultSector** ((eq:submult) with (eq:B), lines 713-719, for every start vector in the
sector `E = ∅`, as line 1008 uses it): Core's `Reg.Submult` with `bu` replaced by any `u`
with `Π_0 u = u`. (i) `|⟨u,(A A^*)^R u⟩| ≤ ‖u‖² c^{2R}` for every bound `c` of `Π_B A Π_B`, when
`K R ≤ B`; (ii) bounds of the `Π_B A^{St,I} Π_B` add up to a bound of `Π_B A Π_B`. -/
def SubmultSector : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ), JoinedSupport D AAA →
    ∀ R B : ℕ, D.K * R ≤ B →
      (∀ u : RegBasis D → ℂ, PiB D 0 *ᵥ u = u →
        ∀ c : ℝ, IsBound (PiB D B * bA D AAA * PiB D B) c →
          ‖star u ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ u)‖ ≤ normSq u * c ^ (2 * R)) ∧
      (∀ c : Finset (Fin D.K) → Finset (Fin D.K) → ℝ,
        (∀ St I, IsBound (PiB D B * ASI D AAA St I * PiB D B) (c St I)) →
        IsBound (PiB D B * bA D AAA * PiB D B) (∑ St, ∑ I, c St I))

end EngineGParts
end


-- 原模块 EngineGRoot401
section
/-!
# Root of target G (EngineDet, the paper line 1008) from its pieces

`EngineG.G` from the frozen pieces `EngineGParts.VacG` (n25), `EngineGParts.SectorG` (n27),
`EngineGParts.SplitG` (n28), `EngineGParts.SubmultSector` (n32) and Core's `Reg.LiftNorm`
(n43) and `Reg.VacuumNorm` (n45), in that order.

* the pin is `SplitG` (first part);
* (a) is `VacG`;
* (b): `(A A^*)^R = W W^*` (`W = (A A^*)^m` or `(A A^*)^m A`), so `⟨u,(A A^*)^R u⟩ = ‖W^* u‖²`;
* (c): `LiftNorm` turns the bounds of `M_B^{St,I}` into bounds of `Π_B A^{St,I} Π_B`,
 `SubmultSector` (ii) adds them to a bound `c'` of `Π_B A Π_B`, and (i) with `SectorG` gives
 `Re M_R^{(G)} ≤ |M_R^{(G)}| ≤ ‖u_G‖² c'^{2R}`; summing with `SplitG` (second part) and
 `VacuumNorm` (`‖u‖² ≤ 1`) gives `≤ c'^{2R}`.
-/

namespace EngineGRoot401

open Reg Matrix Engine

/-- `⟨u, (M M^*)^R u⟩` is a nonnegative real. -/
theorem psd_moment {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (u : ι → ℂ)
    (R : ℕ) :
    (star u ⬝ᵥ ((M * Mᴴ) ^ R *ᵥ u)).im = 0 ∧ 0 ≤ (star u ⬝ᵥ ((M * Mᴴ) ^ R *ᵥ u)).re := by
  have hX : (M * Mᴴ)ᴴ = M * Mᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' R
  · have e : (M * Mᴴ) ^ (2 * m) = (M * Mᴴ) ^ m * ((M * Mᴴ) ^ m)ᴴ := by
      rw [Matrix.conjTranspose_pow, hX, two_mul, pow_add]
    rw [e, dot_QQh]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact normSq_nonneg' _⟩
  · have e : (M * Mᴴ) ^ (2 * m + 1) = ((M * Mᴴ) ^ m * M) * ((M * Mᴴ) ^ m * M)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
        show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [e, dot_QQh]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact normSq_nonneg' _⟩

/-- **Root of G** from `VacG`, `SectorG`, `SplitG`, `SubmultSector`, `LiftNorm`, `VacuumNorm`. -/
theorem g_of (hVac : EngineGParts.VacG) (hSec : EngineGParts.SectorG)
    (hSplit : EngineGParts.SplitG) (hSub : EngineGParts.SubmultSector)
    (hLN : Reg.LiftNorm) (hVN : Reg.VacuumNorm) : EngineG.G := by
  intro D
  refine ⟨(hSplit D).1, ?_⟩
  intro AAA hLA hJS hV hnu R c hc
  have ha : ∀ G : Finset D.S,
      momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G) :=
    fun G => hVac D AAA hLA R G
  refine ⟨ha, fun G => ?_, ?_⟩
  · rw [ha G]
    exact psd_moment _ _ _
  · have hB : IsBound (PiB D (D.K * R) * bA D AAA * PiB D (D.K * R)) (∑ St, ∑ I, c St I) :=
      (hSub D AAA hJS R (D.K * R) le_rfl).2 c
        (fun St I => hLN D AAA St I (D.K * R) (c St I) (hc St I))
    have hG : ∀ G : Finset D.S,
        (momentG D AAA R G).re ≤ normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) := by
      intro G
      calc (momentG D AAA R G).re ≤ ‖momentG D AAA R G‖ := Complex.re_le_norm _
        _ = ‖star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)‖ := by rw [ha G]
        _ ≤ normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) :=
          (hSub D AAA hJS R (D.K * R) le_rfl).1 (uG D G) (hSec D G) _ hB
    have hnorm : normSq (bu D) ≤ 1 := (hVN D hV hnu).2.2.2
    have hpow : 0 ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    calc (∑ G ∈ Finset.univ.filter (IsG D), (momentG D AAA R G).re)
        ≤ ∑ G ∈ Finset.univ.filter (IsG D), normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) :=
          Finset.sum_le_sum (fun G _ => hG G)
      _ = normSq (bu D) * (∑ St, ∑ I, c St I) ^ (2 * R) := by
          rw [← Finset.sum_mul, (hSplit D).2]
      _ ≤ 1 * (∑ St, ∑ I, c St I) ^ (2 * R) := mul_le_mul_of_nonneg_right hnorm hpow
      _ = (∑ St, ∑ I, c St I) ^ (2 * R) := one_mul _

end EngineGRoot401
end


-- 原模块 EngineHPieces
section
/-!
Optional independently provable components of Engine.H.
They import the frozen statement rather than duplicating its definitions.
The complex order below is Mathlib's order on real complex numbers.
-/

namespace Engine

open Matrix
open scoped ComplexOrder

/-- The spectral/Jensen component, for every positive semidefinite matrix.
This is proposed as a proof input for H(a), not as an extra hypothesis in H.
-/
def HMoment : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (R : ℕ),
    M.PosSemidef → 1 ≤ R →
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ∧
    0 ≤ Reg.normSq f ∧
    0 ≤ (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ∧
    (Reg.normSq f = 0 →
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 ∧
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) = (if R = 1 then 1 else 0) ∧
      Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) = (if R = 1 then 1 else 0)) ∧
    ((star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 →
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 0 ∧
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) = 0)

/-- The supported-vector trace bound for an arbitrary PSD matrix.
There is no power or nonempty-support hypothesis. H(c) uses M=B^R.
-/
def HTrace : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (S : Finset ι),
    M.PosSemidef → (∀ i : ι, i ∉ S → f i = 0) →
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      (∑ i ∈ S, (M i i).re) * ∑ i ∈ S, ‖f i‖ ^ 2

end Engine
end


-- 原模块 EngineHRootProof
section
namespace Engine

open Matrix
open scoped ComplexOrder

private theorem normSq_eq_re_dot {ι : Type} [Fintype ι] (f : ι → ℂ) :
    Reg.normSq f = (star f ⬝ᵥ f).re := by
  simp only [Reg.normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem adjoint_dot {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℂ) (f h : ι → ℂ) :
    star (Aᴴ *ᵥ f) ⬝ᵥ h = star f ⬝ᵥ (A *ᵥ h) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private theorem dot_cauchy {ι : Type} [Fintype ι] (f h : ι → ℂ) :
    ‖star f ⬝ᵥ h‖ ≤ Real.sqrt (Reg.normSq f) * Real.sqrt (Reg.normSq h) := by
  calc
    ‖star f ⬝ᵥ h‖ ≤ ∑ i, ‖star (f i) * h i‖ := norm_sum_le _ _
    _ = ∑ i, ‖f i‖ * ‖h i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (Reg.normSq f) * Real.sqrt (Reg.normSq h) := by
      simpa only [Reg.normSq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖h i‖)

private theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    Real.sqrt (x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem pairing_of_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (f h : ι → ℂ) (R : ℕ)
    (hN : 0 ≤ Reg.normSq f)
    (hM : 0 ≤ (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re)
    (hm : (star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (R : ℝ))) :
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h) * Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
        (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) := by
  have hn : Reg.normSq (Aᴴ *ᵥ f) = (star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re := by
    rw [normSq_eq_re_dot, adjoint_dot, Matrix.mulVec_mulVec]
  have hs := Real.sqrt_le_sqrt hm
  have he : (1 / (R : ℝ)) / 2 = 1 / (2 * (R : ℝ)) := by ring
  rw [Real.sqrt_mul (Real.rpow_nonneg hN _), sqrt_rpow hN, sqrt_rpow hM, he] at hs
  calc
    ‖star f ⬝ᵥ (A *ᵥ h)‖ = ‖star (Aᴴ *ᵥ f) ⬝ᵥ h‖ := congrArg norm (adjoint_dot A f h).symm
    _ ≤ Real.sqrt (Reg.normSq (Aᴴ *ᵥ f)) * Real.sqrt (Reg.normSq h) := dot_cauchy _ _
    _ = Real.sqrt (Reg.normSq h) * Real.sqrt ((star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re) := by
      rw [hn, mul_comm]
    _ ≤ Real.sqrt (Reg.normSq h) *
        (Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
          (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ)))) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem h_of (hm : HMoment) (ht : HTrace) : H := by
  constructor
  · intro ι _ _ A f h R hR
    have hB := Matrix.posSemidef_self_mul_conjTranspose A
    obtain ⟨ha, hN, hM, hzN, hzM⟩ := hm ι (A * Aᴴ) f R hB hR
    exact ⟨ha, pairing_of_moment A f h R hN hM ha,
      fun S hs => ht ι ((A * Aᴴ) ^ R) f S (hB.pow R) hs,
      hN, hM, hzN, hzM⟩
  · norm_num [Reg.normSq]

end Engine
end


-- 原模块 EngineGVac401
section
/-!
# Proof of `EngineGParts.VacG` (n25): the per-list vacuum identity

Core's proof of `Reg.VacuumIdentity` (RegVacuumProof.lean, verified there) with the
root vector restricted to the list `G`. `Reg.Vacuum.Finite.moment_transfer` holds for every vector
on the register basis; here it is applied to `rootVecG D G = C · 1_{pos = root ∧ grp = G}`, whose
fibre over `ω` is `u_{ω,G}` (`uomG_entry`) and whose multiple `weight · rootVecG` is `u_G`
(`uG_eq`). `weight_sq` gives the factor `(card Ω)⁻¹`. Only `LinesAgree` is used (through
`Reg.Vacuum.bA_delta`).
-/

namespace EngineGVac401

open Reg Matrix Engine

/-- `C` on the register vectors of the states `(e_1, G)`, `0` elsewhere. -/
noncomputable def rootVecG (D : Setup) (G : Finset D.S) : RegBasis D → ℂ :=
  fun x => if pos x.1.1 = D.root ∧ grp x.1.1 = G then (C D : ℂ) else 0

theorem uG_eq (D : Setup) (G : Finset D.S) :
    uG D G = Reg.Vacuum.weight D • rootVecG D G := by
  funext x
  simp only [uG, bu, Reg.Vacuum.weight, rootVecG, Pi.smul_apply, smul_eq_mul]
  by_cases hg : grp x.1.1 = G
  · by_cases hr : pos x.1.1 = D.root
    · rw [ite_eq_left hg, ite_eq_left hr, ite_eq_left ⟨hr, hg⟩, mul_assoc, Finset.prod_mul_prod_compl,
        mul_comm]
    · rw [ite_eq_left hg, ite_eq_right hr, ite_eq_right (fun h => hr h.1), mul_zero]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg h.2), mul_zero]

theorem uomG_entry (D : Setup) (G : Finset D.S) (w : Omega D) (s : State D) :
    uomG D w G s = if Reg.Vacuum.Pinned D s w then
      (if pos s = D.root ∧ grp s = G then (C D : ℂ) else 0) else 0 := by
  classical
  unfold uomG
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · by_cases hr : pos s = D.root ∧ grp s = G
    · simp [hr, PiOm, Matrix.mulVec_single_one, Reg.Vacuum.Pinned]
    · simp only [ite_eq_right hr, Pi.zero_apply, ite_self]
  · intro t _ hts
    by_cases hr : pos t = D.root ∧ grp t = G
    · simp [hr, PiOm, Matrix.mulVec_single_one, Matrix.col, Matrix.diagonal, hts, Ne.symm hts]
    · simp only [ite_eq_right hr, Pi.zero_apply]
  · simp

theorem vacG : EngineGParts.VacG := by
  classical
  intro D A hA R G
  let p : State D × Omega D → Prop := fun a => Reg.Vacuum.Pinned D a.1 a.2
  have hb : Reg.Vacuum.Finite.reg p A = bA D A := by
    ext x y
    exact (Reg.Vacuum.bA_delta D A hA x y).symm
  have hf (w : Omega D) : Reg.Vacuum.Finite.fibre p A w = Aom D A w := by
    ext s t
    exact (Reg.Vacuum.aom_entry D A w s t).symm
  have hu (w : Omega D) :
      (fun s => Reg.Vacuum.Finite.extend p (rootVecG D G) (s, w)) = uomG D w G := by
    funext s
    rw [uomG_entry]
    simp only [Reg.Vacuum.Finite.extend, p, rootVecG]
    split_ifs <;> rfl
  have hm := Reg.Vacuum.Finite.moment_transfer p A (rootVecG D G) R
  simp only [hb, hf, hu] at hm
  unfold momentG
  rw [hm, uG_eq]
  rw [Matrix.mulVec_smul]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, mul_comm (Reg.Vacuum.weight D) (star (Reg.Vacuum.weight D)),
    Reg.Vacuum.weight_sq]

end EngineGVac401
end


-- 原模块 EngineGSector401
section
/-!
# Proof of `EngineGParts.SectorG` (n27): `Π_0 u_G = u_G`

`Π_0` is block-diagonal in the state (`PiB D B x y = 0` unless `x.1.1 = y.1.1`), and `u_G` is `bu`
on the states with list `G` and `0` elsewhere, so `(Π_0 u_G)(x)` is `(Π_0 bu)(x) = bu(x)` when the
list of `x` is `G` and `0` otherwise. `Π_0 bu = bu` is Core's `Reg.PiB_bu` (RegSector.lean).
-/

namespace EngineGSector401

open Reg Matrix Engine

theorem sectorG : EngineGParts.SectorG := by
  intro D G
  funext x
  have h := congrFun (PiB_bu (D := D)) x
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  by_cases hg : grp x.1.1 = G
  · have key : ∀ y : RegBasis D, PiB D 0 x y * uG D G y = PiB D 0 x y * bu D y := by
      intro y
      by_cases hxy : x.1.1 = y.1.1
      · have hy : grp y.1.1 = G := by rw [← hxy]; exact hg
        simp only [uG, ite_eq_left hy]
      · have h0 : PiB D 0 x y = 0 := by
          simp only [PiB, ite_eq_right hxy]
        rw [h0, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => key y), h]
    simp only [uG, ite_eq_left hg]
  · have key : ∀ y : RegBasis D, PiB D 0 x y * uG D G y = 0 := by
      intro y
      by_cases hxy : x.1.1 = y.1.1
      · have hy : ¬ grp y.1.1 = G := by rw [← hxy]; exact hg
        simp only [uG, ite_eq_right hy, mul_zero]
      · have h0 : PiB D 0 x y = 0 := by
          simp only [PiB, ite_eq_right hxy]
        rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_const_zero]
    simp only [uG, ite_eq_right hg]

end EngineGSector401
end


-- 原模块 EngineGSplit401
section
/-!
# Proof of `EngineGParts.SplitG` (n28): `∑_G u_G = bu` and `∑_G ‖u_G‖² = ‖bu‖²`

Each register vector `x` has exactly one list, `grp x.1.1`, and it is a list (`x.1.1` is a state),
so at `x` exactly one term of each sum survives.
-/

namespace EngineGSplit401

open Reg Matrix Engine

theorem splitG : EngineGParts.SplitG := by
  intro D
  have hmem : ∀ x : RegBasis D, grp x.1.1 ∈ Finset.univ.filter (IsG D) := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.1.2⟩
  refine ⟨?_, ?_⟩
  · funext x
    rw [Finset.sum_apply]
    simp only [uG]
    rw [Finset.sum_ite_eq, ite_eq_left (hmem x)]
  · unfold normSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h : ∀ G : Finset D.S,
        ‖uG D G x‖ ^ 2 = if grp x.1.1 = G then ‖bu D x‖ ^ 2 else 0 := by
      intro G
      simp only [uG]
      split_ifs <;> simp
    simp only [h]
    rw [Finset.sum_ite_eq, ite_eq_left (hmem x)]

end EngineGSplit401
end


-- 原模块 EngineGSubmult401
section
/-!
# Proof of `EngineGParts.SubmultSector` (n32) from `Reg.Split` (n35) and `Reg.Raise` (n37)

Core's proof of `Reg.Submult` (RegSubmultProof.lean, verified there), with the start
vector `bu` replaced by any `u` with `Π_0 u = u`: that proof uses `bu` only through `PiB_bu`, in
the base case of `chain`. Everything else is unchanged.

(i) By Raise, each factor `X ∈ {bA, bAᴴ}` sends the range of `Π_b` into the range of `Π_{b+K}`;
while `b + K ≤ B`, `X v = (Π_B X Π_B) v`, so `‖X v‖ ≤ c ‖v‖`. With `W = (bA bAᴴ)^m` for `R = 2m`
and `W = bAᴴ (bA bAᴴ)^m` for `R = 2m+1`, `⟨u, (bA bAᴴ)^R u⟩ = ‖W u‖² ≤ c^{2R} ‖u‖²`.
(ii) By Split, `Π_B bA Π_B = ∑ Π_B bA^{St,I} Π_B`, and bounds add.
-/

namespace EngineGSubmult401

open Reg Matrix Engine

theorem submultSector (hS : Reg.Split) (hR : Reg.Raise) : EngineGParts.SubmultSector := by
  intro D AAA hJ R B hRB
  have hRa : ∀ b, PiB D (b + D.K) * bA D AAA * PiB D b = bA D AAA * PiB D b :=
    fun b => (hR D AAA hJ b).1
  have hRh : ∀ b, PiB D (b + D.K) * (bA D AAA)ᴴ * PiB D b = (bA D AAA)ᴴ * PiB D b :=
    fun b => (hR D AAA hJ b).2
  refine ⟨fun u hu c hc => ?_, fun c hc => ?_⟩
  · -- (i)
    have hcH : IsBound (PiB D B * (bA D AAA)ᴴ * PiB D B) c := by
      have := isBound_conjTranspose hc
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, PiB_herm, ← Matrix.mul_assoc]
        at this
    have step : ∀ X : Matrix (RegBasis D) (RegBasis D) ℂ,
        (∀ b, PiB D (b + D.K) * X * PiB D b = X * PiB D b) →
        IsBound (PiB D B * X * PiB D B) c →
        ∀ (b : ℕ) (v : RegBasis D → ℂ), PiB D b *ᵥ v = v → b + D.K ≤ B →
          PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v ∧ normSq (X *ᵥ v) ≤ c ^ 2 * normSq v := by
      intro X hX hXc b v hv hb
      have e1 : PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v := by
        have h := congrArg (fun M => M *ᵥ v) (hX b)
        simp only [← Matrix.mulVec_mulVec, hv] at h
        exact h
      refine ⟨e1, ?_⟩
      have e2 : PiB D B *ᵥ v = v := by
        rw [← hv, Matrix.mulVec_mulVec, PiB_mono (by omega : b ≤ B)]
      have e3 : PiB D B *ᵥ (X *ᵥ v) = X *ᵥ v := by
        rw [← e1, Matrix.mulVec_mulVec, PiB_mono hb]
      have e4 : (PiB D B * X * PiB D B) *ᵥ v = X *ᵥ v := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e2, e3]
      rw [← e4]
      exact hXc.2 v
    have chain : ∀ j : ℕ, 2 * j * D.K ≤ B →
        PiB D (2 * j * D.K) *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u) =
          (bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u ∧
        normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u) ≤ c ^ (4 * j) * normSq u := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [hu]
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by nlinarith)
        obtain ⟨h3, h4⟩ := step _ hRh hcH (2 * j * D.K) _ h1 (by nlinarith)
        obtain ⟨h5, h6⟩ := step _ hRa hc (2 * j * D.K + D.K) _ h3 (by nlinarith)
        have ev : (bA D AAA * (bA D AAA)ᴴ) ^ (j + 1) *ᵥ u =
            bA D AAA *ᵥ ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) := by
          rw [pow_succ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [ev]
        refine ⟨?_, ?_⟩
        · rw [show 2 * (j + 1) * D.K = 2 * j * D.K + D.K + D.K by ring]
          exact h5
        · calc _ ≤ c ^ 2 * normSq ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) := h6
            _ ≤ c ^ 2 * (c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) :=
                mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
            _ ≤ c ^ 2 * (c ^ 2 * (c ^ (4 * j) * normSq u)) := by gcongr
            _ = c ^ (4 * (j + 1)) * normSq u := by ring
    have hX : (bA D AAA * (bA D AAA)ᴴ)ᴴ = bA D AAA * (bA D AAA)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' R
    · -- R = 2m: (bA bAᴴ)^(2m) = W Wᴴ with W = (bA bAᴴ)^m
      have hm := chain m (by rw [show 2 * m * D.K = D.K * (2 * m) by ring]; exact hRB)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m) =
          (bA D AAA * (bA D AAA)ᴴ) ^ m * ((bA D AAA * (bA D AAA)ᴴ) ^ m)ᴴ := by
        rw [Matrix.conjTranspose_pow, hX, two_mul, pow_add]
      rw [e, dot_QQh, Matrix.conjTranspose_pow, hX, Complex.norm_real,
        Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ (4 * m) * normSq u := hm.2
        _ = normSq u * c ^ (2 * (2 * m)) := by ring
    · -- R = 2m+1: (bA bAᴴ)^(2m+1) = Q Qᴴ with Q = (bA bAᴴ)^m bA
      have hm := chain m (by nlinarith)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m + 1) =
          ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA) *
            ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
          show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ']
        simp only [Matrix.mul_assoc]
      obtain ⟨_, h4⟩ := step _ hRh hcH (2 * m * D.K) _ hm.1 (by nlinarith)
      rw [e, dot_QQh, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
        ← Matrix.mulVec_mulVec, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ m *ᵥ u) := h4
        _ ≤ c ^ 2 * (c ^ (4 * m) * normSq u) := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg c)
        _ = normSq u * c ^ (2 * (2 * m + 1)) := by ring
  · -- (ii)
    have e : PiB D B * bA D AAA * PiB D B =
        ∑ St : Finset (Fin D.K), ∑ I : Finset (Fin D.K), PiB D B * ASI D AAA St I * PiB D B := by
      rw [hS D AAA hJ]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [e]
    exact isBound_sum _ _ _ (fun St _ => isBound_sum _ _ _ (fun I _ => hc St I))

end EngineGSubmult401
end


-- 原模块 EngineHMomentSpectral
section
namespace Engine
open Matrix
open scoped ComplexOrder

private theorem sq_norm_dot {ι : Type} [Fintype ι] (f : ι → ℂ) :
    Reg.normSq f = (star f ⬝ᵥ f).re := by
  simp only [Reg.normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem adjoint_quad {ι : Type} [Fintype ι]
    (U D : Matrix ι ι ℂ) (f : ι → ℂ) :
    star f ⬝ᵥ ((U * D * Uᴴ) *ᵥ f) =
      star (Uᴴ *ᵥ f) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ f)) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem diagonal_quad {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (g : ι → ℂ) :
    (star g ⬝ᵥ (diagonal (fun i => (t i : ℂ)) *ᵥ g)).re =
      ∑ i, ‖g i‖ ^ 2 * t i := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- Simultaneous coordinates for every natural matrix power, including power zero. -/
theorem moment_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (hM : M.PosSemidef) :
    ∃ (w t : ι → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧
      Reg.normSq f = ∑ i, w i ∧
      ∀ k : ℕ, (star f ⬝ᵥ ((M ^ k) *ᵥ f)).re = ∑ i, w i * t i ^ k := by
  let U := hM.1.eigenvectorUnitary
  let g : ι → ℂ := (U : Matrix ι ι ℂ)ᴴ *ᵥ f
  refine ⟨fun i => ‖g i‖ ^ 2, hM.1.eigenvalues,
    fun i => sq_nonneg _, hM.eigenvalues_nonneg, ?_, ?_⟩
  · change Reg.normSq f = Reg.normSq g
    rw [sq_norm_dot, sq_norm_dot]
    dsimp only [g]
    have hu : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  · intro k
    have hp : M ^ k = Unitary.conjStarAlgAut ℂ _ U
        (diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) ^ k) := by
      rw [map_pow, ← hM.1.spectral_theorem]
    rw [Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply] at hp
    change M ^ k = (U : Matrix ι ι ℂ) *
      diagonal ((RCLike.ofReal ∘ hM.1.eigenvalues) ^ k) * (U : Matrix ι ι ℂ)ᴴ at hp
    rw [hp, adjoint_quad]
    have hd : (RCLike.ofReal ∘ hM.1.eigenvalues) ^ k =
        (fun i => ((hM.1.eigenvalues i ^ k : ℝ) : ℂ)) := by
      ext i
      simp
    rw [hd, diagonal_quad]

end Engine
end


-- 原模块 EngineHMomentMean
section
namespace Engine

/-- Unnormalized weighted power mean for nonnegative weights of positive total mass. -/
theorem weighted_moment_bound {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hN : 0 < ∑ i, w i) (R : ℕ) (hR : 1 ≤ R) :
    (∑ i, w i * t i) ≤
      (∑ i, w i) ^ (1 - 1 / (R : ℝ)) * (∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) := by
  let N : ℝ := ∑ i, w i
  have hpos : 0 < N := hN
  have hw' : ∑ i, w i / N = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  have ha := Real.arith_mean_le_rpow_mean Finset.univ
    (fun i => w i / N) t (fun i _ => div_nonneg (hw i) hpos.le) hw'
    (fun i _ => ht i) (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR)
  have hm : (∑ i, w i * t i) / N ≤
      ((∑ i, w i * t i ^ R) / N) ^ (1 / (R : ℝ)) := by
    simpa only [Real.rpow_natCast, div_mul_eq_mul_div, ← Finset.sum_div] using ha
  have hmR : 0 ≤ ∑ i, w i * t i ^ R :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (ht i) R))
  have hmul := (div_le_iff₀ hpos).mp hm
  rw [Real.div_rpow hmR hpos.le] at hmul
  calc
    (∑ i, w i * t i) ≤
        ((∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) / N ^ (1 / (R : ℝ))) * N := hmul
    _ = N ^ (1 - 1 / (R : ℝ)) * (∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
      ring

end Engine
end


-- 原模块 EngineHMomentProof
section
namespace Engine
open Matrix
open scoped ComplexOrder

private theorem normSq_nonneg {ι : Type} [Fintype ι] (f : ι → ℂ) :
    0 ≤ Reg.normSq f := Finset.sum_nonneg (fun i _ => sq_nonneg ‖f i‖)

private theorem zero_of_normSq_zero {ι : Type} [Fintype ι]
    (f : ι → ℂ) (hz : Reg.normSq f = 0) : f = 0 := by
  funext i
  have hi : ‖f i‖ ^ 2 ≤ Reg.normSq f :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖f j‖) (Finset.mem_univ i)
  have hi0 : ‖f i‖ ^ 2 = 0 := le_antisymm (hz ▸ hi) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)

private theorem first_moment_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (R : ℕ)
    (hM : M.PosSemidef) (hR : 1 ≤ R) :
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) := by
  by_cases hz : Reg.normSq f = 0
  · have hf := zero_of_normSq_zero f hz
    simp [hf, Reg.normSq]
    positivity
  · obtain ⟨w, t, hw, ht, hn, hk⟩ := moment_spectral M f hM
    have hpos : 0 < ∑ i, w i := by
      rw [← hn]
      exact lt_of_le_of_ne (normSq_nonneg f) (Ne.symm hz)
    have hk1 : (star f ⬝ᵥ (M *ᵥ f)).re = ∑ i, w i * t i := by
      simpa only [pow_one] using hk 1
    rw [hk1, hk R, hn]
    exact weighted_moment_bound w t hw ht hpos R hR

/-- The exact frozen interpolation statement, including all zero-base conclusions. -/
theorem h_moment : HMoment := by
  intro ι _ _ M f R hM hR
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine ⟨first_moment_bound M f R hM hR, normSq_nonneg f,
    (hM.pow R).re_dotProduct_nonneg f, ?_, ?_⟩
  · intro hz
    have hf := zero_of_normSq_zero f hz
    have hq : (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 := by simp [hf]
    refine ⟨hq, ?_⟩
    by_cases h1 : R = 1
    · subst R
      simp [hz]
    · have hgt : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
      have he : 0 < 1 - 1 / (R : ℝ) := sub_pos.mpr ((div_lt_one hRpos).mpr hgt)
      have he2 : 0 < (1 - 1 / (R : ℝ)) / 2 := by positivity
      rw [hz, ite_eq_right h1]
      exact ⟨Real.zero_rpow (ne_of_gt he), Real.zero_rpow (ne_of_gt he2)⟩
  · intro hq
    rw [hq]
    constructor
    · exact Real.zero_rpow (by positivity)
    · exact Real.zero_rpow (by positivity)

end Engine
end


-- 原模块 Trace394
section
namespace Engine.Trace394

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

lemma real_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  simpa only [starRingEnd_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    congrArg Complex.re (Complex.mul_conj z)

lemma rank_one_quadratic (v f : ι → ℂ) :
    (star f ⬝ᵥ (vecMulVec v (star v) *ᵥ f)).re = ‖star v ⬝ᵥ f‖ ^ 2 := by
  have hc : star (star v ⬝ᵥ f) = star f ⬝ᵥ v := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [vecMulVec_mulVec, dotProduct_smul]
  change ((star f ⬝ᵥ v) * (star v ⬝ᵥ f)).re = _
  rw [← hc, mul_comm]
  exact real_mul_star _

lemma supported_cauchy (v f : ι → ℂ) (S : Finset ι)
    (hf : ∀ i : ι, i ∉ S → f i = 0) :
    ‖star v ⬝ᵥ f‖ ^ 2 ≤ (∑ i ∈ S, ‖v i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have hs : star v ⬝ᵥ f = ∑ i ∈ S, star (v i) * f i := by
    change (∑ i, star (v i) * f i) = _
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hf i hi, mul_zero])).symm
  rw [hs]
  have hn : ‖∑ i ∈ S, star (v i) * f i‖ ≤ ∑ i ∈ S, ‖v i‖ * ‖f i‖ := by
    simpa only [norm_mul, norm_star] using
      (norm_sum_le S (fun i => star (v i) * f i))
  calc
    ‖∑ i ∈ S, star (v i) * f i‖ ^ 2 ≤ (∑ i ∈ S, ‖v i‖ * ‖f i‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i ∈ S, ‖v i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖v i‖) (fun i => ‖f i‖)

theorem main : Engine.HTrace := by
  intro ι _ _ M f S hM hf
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  calc
    (star f ⬝ᵥ ((∑ k, vecMulVec (v k) (star (v k))) *ᵥ f)).re =
        ∑ k, ‖star (v k) ⬝ᵥ f‖ ^ 2 := by
      rw [sum_mulVec, dotProduct_sum]
      simp only [Complex.re_sum, rank_one_quadratic]
    _ ≤ ∑ k, (∑ i ∈ S, ‖v k i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
      exact Finset.sum_le_sum (fun k _ => supported_cauchy (v k) f S hf)
    _ = (∑ i ∈ S, ((∑ k, vecMulVec (v k) (star (v k))) i i).re) *
        ∑ i ∈ S, ‖f i‖ ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.sum_apply]
      simp only [Complex.re_sum, vecMulVec_apply, Pi.star_apply, real_mul_star]

end Engine.Trace394
end


-- 原模块 AuditEngine
section
/-! Outside audit of EngineDet: the closed proofs applied in their recorded `--uses` order.
Nothing is assumed. -/
namespace AuditEngine

theorem liftNorm : Reg.LiftNorm := Reg.liftnorm_main Reg.lift_main Reg.grading_main
theorem submultSector : EngineGParts.SubmultSector :=
  EngineGSubmult401.submultSector Reg.split_proof Reg.raise_proof
theorem g : EngineG.G :=
  EngineGRoot401.g_of EngineGVac401.vacG EngineGSector401.sectorG EngineGSplit401.splitG
    submultSector liftNorm Reg.Norm249.vacuumNorm
theorem h : Engine.H := Engine.h_of Engine.h_moment Engine.Trace394.main
end AuditEngine
end

#print axioms AuditEngine.g
#print axioms AuditEngine.h
