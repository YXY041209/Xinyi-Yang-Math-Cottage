module

public import Predecessors.Bridge

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
Hughes v1.0.0，Apache-2.0，见 LICENSE。
本地修改为按依赖次序合并各模块，保留 ThmCof.Low2Body 及其依赖的原始声明。
-/


-- RegDefs

/-!
# Frozen shared definitions for T2 and T3 of Core (the paper lines 638-733)

Abstract data `Setup` (see the statement-map node for the line-by-line map to the paper):
* `K`, `J` : the numbers of bands and the group size minus one (line 640, 655);
* `S` : a finite type of sites, the primes of the bands; `band p : Fin K` is the band of `p`, so the
 bands `P_i = {p | band p = i}` are pairwise disjoint and cover `S` (line 640);
* `L p` : a finite nonempty type, the lines at `p` (the paper's `P^1(F_p)`, of size `p+1`, line 667);
 `n p = card (L p)` replaces the paper's `p+1` everywhere;
* `Pos` : a finite type of positions (the paper's `Zz`, line 650) with a root `root` (the paper's
 `e_1`) and `line z p : L p` (the paper's `[z]_p`, line 667);
* `V i` : a real for each band (the paper's `V_i`, line 640).

A state is `(z, G)` with `G` meeting each band in exactly `J+1` sites (line 655).
All operators are complex matrices in orthonormal bases. A register vector at the state `s = (z,G)`
(line 691) is indexed by `(s, ω)` with `ω : (p : S) → L p` and `ω p = line z p` for `p ∈ G`: the basis
vector `(s, ω)` is `δ_s ⊗ (⊗_{p ∉ G} |ω_p⟩)` with `|l⟩ = sqrt(n_p) 1_{l}` (line 685), the values of `ω`
on `G` being pinned (they carry no information). Quadruples `(z,G,E,λ)` (line 722) are indexed by
`(s, f)` with `f : (p : S) → Option (L p)`, `f p = none` for `p ∈ G`; `E = {p | f p ≠ none}`,
`λ_p = f p`. Only definitions and pins; no proofs.
-/

namespace Reg

open Matrix

/-- The abstract data. -/
structure Setup where
  K : ℕ
  J : ℕ
  S : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  band : S → Fin K
  L : S → Type
  [fL : ∀ p, Fintype (L p)]
  [dL : ∀ p, DecidableEq (L p)]
  [neL : ∀ p, Nonempty (L p)]
  Pos : Type
  [fPos : Fintype Pos]
  [dPos : DecidableEq Pos]
  root : Pos
  line : Pos → (p : S) → L p
  V : Fin K → ℝ

attribute [instance] Setup.fS Setup.dS Setup.fL Setup.dL Setup.neL Setup.fPos Setup.dPos

variable (D : Setup)

/-- `G` meets every band in exactly `J+1` sites (line 655). -/
def IsG (G : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (G.filter (fun p => D.band p = i)).card = D.J + 1

instance (G : Finset D.S) : Decidable (IsG D G) := by unfold IsG; infer_instance

/-- States `(z, G)` (line 655). -/
abbrev State : Type := {x : D.Pos × Finset D.S // IsG D x.2}

/-- The position `z` of a state. -/
def pos {D : Setup} (s : State D) : D.Pos := s.1.1

/-- The set `G` of a state, identified with `⋃ G_i` (line 655). -/
def grp {D : Setup} (s : State D) : Finset D.S := s.1.2

/-- `n_p = card (L p)`, the paper's `p + 1`. -/
def n (p : D.S) : ℕ := Fintype.card (D.L p)

/-- The space `Ω = ∏_p L p` (line 667). -/
abbrev Omega : Type := (p : D.S) → D.L p

/-- `Π_ω` (line 667): diagonal, entry `∏_{p ∈ G} 1_{ω_p = [z]_p}` at `(z, G)`. -/
def PiOm (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  diagonal (fun s => if ∀ p ∈ grp s, ω p = D.line (pos s) p then 1 else 0)

/-- `C_G = ∏_i (V_i^{-(J+1)} (J+1)!)^{1/2}` (line 667). -/
noncomputable def C : ℝ :=
  ∏ i : Fin D.K, Real.sqrt ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ))

/-- `A_ω = Π_ω AAA Π_ω` (line 669). -/
def Aom (AAA : Matrix (State D) (State D) ℂ) (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  PiOm D ω * AAA * PiOm D ω

/-- `u_ω = ∑_G C_G Π_ω δ_{(e_1,G)}` (line 669), the sum over the states `(e_1, G)`. -/
noncomputable def uom (ω : Omega D) : State D → ℂ :=
  ∑ s : State D, if pos s = D.root then (C D : ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0

/-- `M_R = E_ω ⟨u_ω, (A_ω A_ω^*)^R u_ω⟩` (line 669), `E_ω` the uniform average over `Ω`. -/
noncomputable def moment (AAA : Matrix (State D) (State D) ℂ) (R : ℕ) : ℂ :=
  (Fintype.card (Omega D) : ℂ)⁻¹ *
    ∑ ω : Omega D, star (uom D ω) ⬝ᵥ ((Aom D AAA ω * (Aom D AAA ω)ᴴ) ^ R *ᵥ uom D ω)

/-- Register basis vectors `(s, ω)`, `ω` pinned to the lines of `z` on `G` (line 691, 701). -/
abbrev RegBasis : Type := {x : State D × Omega D // ∀ p ∈ grp x.1, x.2 p = D.line (pos x.1) p}

/-- `⟨l|0⟩ = n_p^{-1/2}` (eq:overlap, line 687): the coordinates of the vacuum `|0⟩ = 1`. -/
noncomputable def ov (p : D.S) : ℂ := ((Real.sqrt (n D p : ℝ))⁻¹ : ℝ)

/-- `P_p = |0⟩⟨0|` in the basis `|l⟩` (line 689): entry `⟨l|0⟩⟨0|l'⟩`. -/
noncomputable def Pvac (p : D.S) : Matrix (D.L p) (D.L p) ℂ := fun _ _ => ov D p * ov D p

/-- `Q_p = 1 - P_p` (line 689). -/
noncomputable def Qvac (p : D.S) : Matrix (D.L p) (D.L p) ℂ := 1 - Pvac D p

/-- Kronecker delta `⟨a|b⟩`. -/
def kd {α : Type} [DecidableEq α] (a b : α) : ℂ := if a = b then 1 else 0

/-- `X_{s,t}` (line 691), entry from `y = (t, ω')` to `x = (s, ω)`: evaluate each register
`b ∈ G_s \ G_t` against `⟨[z_s]_b|`, create each register `a ∈ G_t \ G_s` in `|[z_t]_a⟩`, the identity
on the registers outside `G_s ∪ G_t`. For joined `s, t` these are the `b_i` and `a_i` of line 661. -/
def Xent (x y : RegBasis D) : ℂ :=
  (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p)) *
  (∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p)) *
  (∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p))

/-- `bold A` (line 691): the blocks `AAA(s,t) X_{s,t}`. -/
def bA (AAA : Matrix (State D) (State D) ℂ) : Matrix (RegBasis D) (RegBasis D) ℂ :=
  fun x y => AAA x.1.1 y.1.1 * Xent D x y

/-- `bold u` (line 693): `∑_G C_G ∏_{p∈G} (p+1)^{-1/2} δ_{(e_1,G)} ⊗ vac^⊗`; the coordinate of
`vac^⊗` at `(s, ω)` is `∏_{p ∉ G} ⟨ω_p|0⟩`. -/
noncomputable def bu : RegBasis D → ℂ := fun x =>
  if pos x.1.1 = D.root then
    (C D : ℂ) * (∏ p ∈ grp x.1.1, ov D p) * (∏ p ∈ (grp x.1.1)ᶜ, ov D p)
  else 0

/-- The registers at `s`: the sites outside `G` (line 691). -/
def regs {D : Setup} (s : State D) : Finset D.S := (grp s)ᶜ

/-- Entry of the projection onto the sector `E` at `s` (line 709):
`⊗_{p ∈ E} Q_p ⊗ ⊗_{p ∈ regs s \ E} P_p`. -/
noncomputable def secEnt (s : State D) (E : Finset D.S) (ω ω' : Omega D) : ℂ :=
  (∏ p ∈ E, Qvac D p (ω p) (ω' p)) * ∏ p ∈ regs s \ E, Pvac D p (ω p) (ω' p)

/-- `Π_B` (line 713): the projection onto the sum of the sectors with `|E| ≤ B`. -/
noncomputable def PiB (B : ℕ) : Matrix (RegBasis D) (RegBasis D) ℂ := fun x y =>
  if x.1.1 = y.1.1 then
    ∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B), secEnt D x.1.1 E x.1.2 y.1.2
  else 0

/-- `bold A^{St,I}` (eq:split, line 711), entry from `y = (t, ω')` to `x = (s, ω)`: for
`b ∈ G_s \ G_t`, `⟨[z_s]_b| Q_b` if `band b ∈ I`, else `⟨0|_b / sqrt(n_b)`; for `a ∈ G_t \ G_s`,
`Q_a |[z_t]_a⟩` if `band a ∈ St`, else `|0⟩_a / sqrt(n_a)`; the identity on the other registers. -/
noncomputable def ASI (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) :
    Matrix (RegBasis D) (RegBasis D) ℂ := fun x y =>
  AAA x.1.1 y.1.1 *
  (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p)) *
  (∏ p ∈ grp x.1.1 \ grp y.1.1,
      if D.band p ∈ I then Qvac D p (D.line (pos x.1.1) p) (y.1.2 p) else ov D p * ov D p) *
  (∏ p ∈ grp y.1.1 \ grp x.1.1,
      if D.band p ∈ St then Qvac D p (x.1.2 p) (D.line (pos y.1.1) p) else ov D p * ov D p)

/-- Quadruples `(z, G, E, λ)` (line 722) as `(s, f)`, `f p = none` on `G`. -/
abbrev Quad : Type :=
  {x : State D × ((p : D.S) → Option (D.L p)) // ∀ p ∈ grp x.1, x.2 p = none}

/-- The excited set `E = {p | f p ≠ none}` of a quadruple. -/
def exc {D : Setup} (q : Quad D) : Finset D.S := Finset.univ.filter (fun p => (q.1.2 p).isSome)

/-- `ι` (line 722): `(z,G,E,λ) ↦ δ_{(z,G)} ⊗ ⊗_{q ∈ E} Q_q|λ_q⟩ ⊗ vac^⊗`, entry at `(s, ω)`. -/
noncomputable def iota : Matrix (RegBasis D) (Quad D) ℂ := fun x q =>
  if x.1.1 = q.1.1 then
    ∏ p ∈ regs x.1.1, (q.1.2 p).elim (ov D p) (fun l => Qvac D p (x.1.2 p) l)
  else 0

/-- `bold M^{St,I}` (eq:lift, lines 724-728), entry from `t = (t, f')` to `s = (s, f)`. -/
noncomputable def MSI (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) :
    Matrix (Quad D) (Quad D) ℂ := fun q q' =>
  AAA q.1.1 q'.1.1 *
  (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ, if q.1.2 p = q'.1.2 p then 1 else 0) *
  (∏ p ∈ grp q.1.1 \ grp q'.1.1,
      if D.band p ∈ I then (if q'.1.2 p = some (D.line (pos q.1.1) p) then 1 else 0)
      else (if q'.1.2 p = none then ov D p else 0)) *
  (∏ p ∈ grp q'.1.1 \ grp q.1.1,
      if D.band p ∈ St then (if q.1.2 p = some (D.line (pos q'.1.1) p) then 1 else 0)
      else (if q.1.2 p = none then ov D p else 0))

/-- The coordinate projection onto `𝔅_B` (quadruples with `|E| ≤ B`). -/
def FB (B : ℕ) : Matrix (Quad D) (Quad D) ℂ :=
  diagonal (fun q => if (exc q).card ≤ B then 1 else 0)

/-- `𝔅_B` (line 722). -/
abbrev QuadB (B : ℕ) : Type := {q : Quad D // (exc q).card ≤ B}

/-- `bold M_B^{St,I}`: the restriction of `bold M^{St,I}` to `𝔅_B` on both sides (line 728). -/
noncomputable def MB (AAA : Matrix (State D) (State D) ℂ) (St I : Finset (Fin D.K)) (B : ℕ) :
    Matrix (QuadB D B) (QuadB D B) ℂ :=
  (MSI D AAA St I).submatrix Subtype.val Subtype.val

/-- `ν_i(p) = (V_i (p+1))^{-1}` for `p ∈ P_i` (line 640). -/
noncomputable def nu (p : D.S) : ℝ := (D.V (D.band p) * (n D p : ℝ))⁻¹

/-- Joined states (line 661): `|G_i ∩ G'_i| = J` for every `i`. -/
def Joined (s t : State D) : Prop :=
  ∀ i : Fin D.K, ((grp s ∩ grp t).filter (fun p => D.band p = i)).card = D.J

/-- Hypothesis: `AAA` vanishes off joined pairs (line 665). -/
def JoinedSupport (AAA : Matrix (State D) (State D) ℂ) : Prop :=
  ∀ s t : State D, AAA s t ≠ 0 → Joined D s t

/-- Hypothesis: a nonzero `AAA(s,t)` forces `[z]_p = [z']_p` at every common site (line 701). -/
def LinesAgree (AAA : Matrix (State D) (State D) ℂ) : Prop :=
  ∀ s t : State D, AAA s t ≠ 0 → ∀ p ∈ grp s ∩ grp t, D.line (pos s) p = D.line (pos t) p

/-- Squared Euclidean norm. -/
noncomputable def normSq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `c ≥ 0` bounds the operator norm of `M` (from `ℓ²` to `ℓ²`): `‖M x‖ ≤ c ‖x‖` for every `x`.
The operator norm is the least such `c`. -/
def IsBound {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ x : k → ℂ, normSq (M *ᵥ x) ≤ c ^ 2 * normSq x

/-- A tiny instance for the pins: `K = 1`, `J = 0`, two sites in one band, three lines at each site,
two positions with root `0`, `line z p = z` (read in `Fin 3`), `V = 1`. -/
def tiny : Setup where
  K := 1
  J := 0
  S := Fin 2
  band := fun _ => 0
  L := fun _ => Fin 3
  Pos := Fin 2
  root := 0
  line := fun z _ => Fin.castLE (by decide) z
  V := fun _ => 1

/-- Pins on `tiny`: 4 states, 9 points of `Ω`, 12 register vectors, 16 quadruples, `n = 3`,
`C = 1`, two joined and one non-joined pair, and `AAA` with `LinesAgree` and `JoinedSupport` exists
with a nonzero entry. -/
def DefsPins : Prop :=
  Fintype.card (State tiny) = 4 ∧ Fintype.card (Omega tiny) = 9 ∧
  Fintype.card (RegBasis tiny) = 12 ∧ Fintype.card (Quad tiny) = 16 ∧
  (∀ p, n tiny p = 3) ∧ C tiny = 1 ∧
  (∀ s t : State tiny, Joined tiny s t ↔ grp s ≠ grp t) ∧
  Fintype.card (QuadB tiny 0) = 4 ∧ Fintype.card (QuadB tiny 1) = 16

end Reg


-- CountDefs

/-!
Shared arithmetic definitions for Dirty, the paper line 650.
`PositionSet` has exactly the stated position hypotheses. `CompanionChoice`
records a chosen determinant-one companion separately. All ratios are real
numbers, not elements of R/Z. This module contains definitions, not proofs.
-/

namespace Count

abbrev Vec : Type := ℤ × ℤ

def e1 : Vec := (1, 0)

/-- The determinant of the two column vectors. -/
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1

/-- Primitivity includes vectors with negative coordinates. -/
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)

/-- Exactly the position assumptions on line 650; nonvanishing is not a field. -/
structure PositionSet (rho : ℝ) where
  points : Finset Vec
  primitive : ∀ z ∈ points, Primitive z
  root_mem : e1 ∈ points
  ratio_bounds : ∀ z ∈ points, ∀ z' ∈ points,
    (1 : ℝ) / 16 ≤ tau rho z' / tau rho z ∧
      tau rho z' / tau rho z ≤ 16

/-- The finite type of actual integer-vector positions. -/
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}

/-- The choice allowed on line 650, separate from the position assumptions. -/
structure CompanionChoice {rho : ℝ} (P : PositionSet rho) where
  w : P.Pos → Vec
  det_one : ∀ z : P.Pos, det z.val (w z) = 1

def w_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : Vec := W.w z

/-- The real lift associated to an arbitrary companion `w`. -/
noncomputable def r (rho : ℝ) (z w : Vec) : ℝ :=
  tau rho w / tau rho z

/-- The real lift for the chosen family of companions. -/
noncomputable def r_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : ℝ :=
  r rho z.val (w_z W z)

/-- The exact finite determinant fibre in (eq:count). -/
def detFiber {rho : ℝ} (P : PositionSet rho) (z : Vec) (j : ℤ) : Finset Vec :=
  P.points.filter (fun z' => det z z' = j)

/-- A three-position pin instance, at rho = 1/2. -/
def tinyPoints : Finset Vec := {e1, (1, 1), (2, 1)}

def tinyCompanion (z : Vec) : Vec :=
  if z = e1 then (0, 1) else if z = (1, 1) then (-1, 0) else (1, 1)

/- Closed pins include the existence of an actual PositionSet and companion
choice. Thus no proof of validity is smuggled into a definition of the fixture. -/
def DefsPins : Prop :=
  e1 = (1, 0) ∧
  det (2, 1) (1, 1) = 1 ∧ det (1, 1) (2, 1) = -1 ∧
  Primitive (2, 1) ∧ Primitive (-2, -1) ∧ ¬ Primitive (2, 2) ∧
  ¬ Primitive (0, 0) ∧
  tau ((1 : ℝ) / 2) e1 = 1 ∧
  tau ((1 : ℝ) / 2) (1, 1) = (1 : ℝ) / 2 ∧
  tau ((1 : ℝ) / 2) (2, 1) = (3 : ℝ) / 2 ∧
  (∃ P : PositionSet ((1 : ℝ) / 2),
    P.points = tinyPoints ∧ P.points.card = 3 ∧
    (detFiber P e1 1).card = 2 ∧
    (∃ W : CompanionChoice P,
      (∀ z : P.Pos, w_z W z = tinyCompanion z.val) ∧
      (∀ z : P.Pos, z.val = e1 → r_z W z = -(1 : ℝ) / 2) ∧
      (∀ z : P.Pos, z.val = (1, 1) → r_z W z = -2) ∧
      (∀ z : P.Pos, z.val = (2, 1) → r_z W z = (1 : ℝ) / 3)))

end Count


-- DirtyGen

/-!
# Frozen generic definitions for sec:dirty (the paper lines 663-665, 774-784), over Core's
frozen `RegDefs` (imported by name, byte-identical, sha256 cb2fcd4e...).

Nothing here depends on the arithmetic of positions: these are the parts of (eq:A), (eq:schur) and
(eq:summands) that hold for every `Reg.Setup`, every goodness predicate and every edge kernel. The paper's
instance (sites = band primes, `L p = P^1(F_p)`, positions in `Zz`, the kernel `Ψ` of (eq:kernel) and the
goodness of line 655) is built in a separate file that imports this one, so that the paper's matrices are
literally `Reg.MB D (AAAof D good Ψ) St I B` for that instance.

* `AAAof D good κ` : (eq:A), lines 663-665, for a kernel `κ s t` on pairs of states.
* `gw D q` : the weight `g(z,G,E,λ) = ∏_{q ∈ G ∪ E} (q+1)^{-1/2}` of line 776, with `n_q = card (L q)` in
 place of `q+1` (as everywhere in `RegDefs`; `n_q = q+1` for `L q = P^1(F_q)`).
* `colW D M t`, `rowW D M s` : the weighted column and row sums of (eq:schur), line 777, so that
 `F = sup_t colW D M t` and `Bk = sup_s rowW D M s`.
* `LiftCond D St I q q'` : the conditions of (eq:lift), lines 724-727, in the set form of `Reg.MSI`.
Only definitions; no proofs.
-/

namespace Dirty

open Reg Matrix

variable (D : Setup)

open Classical in
/-- (eq:A), lines 663-665: `AAA(s,t) = 1_good(s) 1_good(t) ∏_{i=1}^K (V_i (J+1))^{-1} κ(s,t)` when `s,t`
are joined (line 661), and `0` otherwise. For the paper, `κ(s,t) = Ψ(z,z';D,a,b)` of (eq:kernel). -/
noncomputable def AAAof (good : State D → Prop) (κ : State D → State D → ℂ) :
    Matrix (State D) (State D) ℂ := fun s t =>
  if Joined D s t ∧ good s ∧ good t then
    ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) * κ s t
  else 0

/-- The weight of line 776: `g(z,G,E,λ) = ∏_{q ∈ G ∪ E} (q+1)^{-1/2}`, with `n_q = card (L q)` for `q+1`.
Here `E = exc q` is the excited set of the quadruple (`RegDefs`). -/
noncomputable def gw (q : Quad D) : ℝ :=
  ∏ p ∈ grp q.1.1 ∪ exc q, (Real.sqrt (n D p : ℝ))⁻¹

/-- The weighted column sum at `t` in (eq:schur), line 777: `∑_s |M(s,t)| g(s)/g(t)`; `F = sup_t` of it. -/
noncomputable def colW {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (t : QuadB D B) : ℝ :=
  ∑ s : QuadB D B, ‖M s t‖ * (gw D s.1 / gw D t.1)

/-- The weighted row sum at `s` in (eq:schur), line 777: `∑_t |M(s,t)| g(t)/g(s)`; `Bk = sup_s` of it. -/
noncomputable def rowW {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s : QuadB D B) : ℝ :=
  ∑ t : QuadB D B, ‖M s t‖ * (gw D t.1 / gw D s.1)

/-- The conditions of (eq:lift), lines 724-727, for the entry from `q' = (z',G',E',λ')` to
`q = (z,G,E,λ)`, in the set form of `Reg.MSI` (for joined states the `b_i` are the sites of `G \ G'` and the
`a_i` those of `G' \ G`, one per band):
* off `G ∪ G'`, `E` and `E'` agree and `λ = λ'` there;
* `b ∈ G \ G'` with `band b ∈ I` : `b ∈ E'` and `λ'_b = [z]_b`; with `band b ∉ I` : `b ∉ E'`;
* `a ∈ G' \ G` with `band a ∈ St` : `a ∈ E` and `λ_a = [z']_a`; with `band a ∉ St` : `a ∉ E`.
(`E ∩ G = ∅` and `E' ∩ G' = ∅` hold for every quadruple.) -/
def LiftCond (St I : Finset (Fin D.K)) (q q' : Quad D) : Prop :=
  (∀ p, p ∉ grp q.1.1 ∪ grp q'.1.1 → q.1.2 p = q'.1.2 p) ∧
  (∀ p ∈ grp q.1.1 \ grp q'.1.1,
    if D.band p ∈ I then q'.1.2 p = some (D.line (pos q.1.1) p) else q'.1.2 p = none) ∧
  (∀ p ∈ grp q'.1.1 \ grp q.1.1,
    if D.band p ∈ St then q.1.2 p = some (D.line (pos q'.1.1) p) else q.1.2 p = none)

open Classical in
/-- Pins on `Reg.tiny` (`K = 1`, `J = 0`, two sites, `n_p = 3`, `V = 1`):
(a) `g = 3^{-1/2}` on quadruples with `E = ∅` and `g = 1/3` otherwise (here `|G| = 1`, `|E| ≤ 1`);
(b) `AAAof` has coefficient `∏_i (V_i (J+1))^{-1} = 1` and support the joined good pairs (`G ≠ G'`);
(c) `LiftCond ∅ ∅`: equal `E, λ` when `G = G'`; `E = E' = ∅` when `G ≠ G'`. -/
def GenPins : Prop :=
  (∀ q : Quad tiny, exc q = ∅ → gw tiny q = (Real.sqrt 3)⁻¹) ∧
  (∀ q : Quad tiny, exc q ≠ ∅ → gw tiny q = 1 / 3) ∧
  (∀ (good : State tiny → Prop) (κ : State tiny → State tiny → ℂ) (s t : State tiny),
    AAAof tiny good κ s t = if grp s ≠ grp t ∧ good s ∧ good t then κ s t else 0) ∧
  (∀ q q' : Quad tiny, LiftCond tiny ∅ ∅ q q' ↔
    ((grp q.1.1 = grp q'.1.1 → q.1.2 = q'.1.2) ∧ (grp q.1.1 ≠ grp q'.1.1 → exc q = ∅ ∧ exc q' = ∅)))

end Dirty


-- DirtyDefs

/-!
# The paper's instance for sec:dirty (the paper lines 638-665, 774-813), frozen definitions.
Imports `DirtyGen` (over Core's `RegDefs`) and `CountDefs` (T1) by name. No proofs.

* `Data` : `K`, `J`, the bands `P_i` (finite sets of naturals; the sites are their primes), the band
 parameters `w_i`, `ρ`, the position set `Zz : Count.PositionSet ρ` and a companion choice `w_z` (line 650).
* `setup X : Reg.Setup` : sites = `(i, p)` with `p` a prime of `P_i`; `band (i,p) = i`; `L (i,p) = P^1(F_p)`
 in the chart `F_p ∪ {∞}` (`Option (ZMod p)`); `Pos = Zz`; `root = e_1`; `line z (i,p) = [z]_p`;
 `V_i = ∑_{p ∈ P_i} 1/p` (line 640).
* `Kern` : `Y`, `d_0`, `η`, `ψ_1` and the comparison coefficient `cmp n` (for the paper
 `cmp n = ∫_{M_1} e(θ n) dθ`, `cmpM1`, line 646).
* `env`, `PsiRaw`, `PsiComp`, `Psi` : (eq:kernel), line 644 (`Psi = PsiRaw - PsiComp` is its bracket).
* `kRaw`, `kComp`, `kPsi` : the kernels on pairs of states, with `D, a, b` of line 661.
* `Test1`, `Test2`, `Good` : the goodness tests of line 655, (4.14) and (4.15) with (eq:sep), in the
 quantifier order of line 655.
The paper's matrices are `Reg.MB (setup X) (Dirty.AAAof (setup X) (Good X k) (kPsi X k)) St I B`.
-/

namespace Dirty

open Reg Count

/-- The paper's data (lines 640, 650). -/
structure Data where
  K : ℕ
  J : ℕ
  band : Fin K → Finset ℕ
  w : Fin K → ℝ
  ρ : ℝ
  Zz : PositionSet ρ
  W : CompanionChoice Zz

variable (X : Data)

/-- The primes of the band `P_i`. -/
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime

/-- The sites: pairs `(i, p)` with `p` a prime of `P_i` (line 640). -/
abbrev Site : Type := (i : Fin X.K) × {p : ℕ // p ∈ P X i}

/-- The prime of a site. -/
def val {X : Data} (q : Site X) : ℕ := q.2.1

/-- The line `[z]_p ∈ P^1(F_p)` (line 667) in the chart `P^1(F_p) = F_p ∪ {∞}`:
`[z_1 : z_2] = z_1/z_2` if `p ∤ z_2`, and `∞ = none` if `p ∣ z_2`. -/
def lineP (p : ℕ) (z : Vec) : Option (ZMod p) :=
  if ((z.2 : ℤ) : ZMod p) = 0 then none else some ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)

/-- `V_i = ∑_{p ∈ P_i} 1/p` (line 640). -/
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p

/-- The paper's `Reg.Setup` (lines 640, 650, 655, 667). -/
noncomputable def setup : Setup where
  K := X.K
  J := X.J
  S := Site X
  band := fun q => q.1
  L := fun q => Option (ZMod q.2.1)
  fL := fun q => by
    haveI : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
    infer_instance
  Pos := X.Zz.Pos
  root := ⟨e1, X.Zz.root_mem⟩
  line := fun z q => lineP q.2.1 z.1
  V := Vb X

/-- `D = ∏_{q ∈ G ∩ G'} q` (line 661) for `s = (z,G)`, `t = (z',G')`. -/
noncomputable def Dprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s ∩ grp t, val (X := X) q

/-- `a = ∏_{q ∈ G' \ G} q` (line 661). -/
noncomputable def aprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp t \ grp s, val (X := X) q

/-- `b = ∏_{q ∈ G \ G'} q` (line 661). -/
noncomputable def bprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s \ grp t, val (X := X) q

/-- The analytic parameters of (eq:kernel): the scales `Y`, `d_0`, the cutoffs `η`, `ψ_1`, and the
comparison coefficient `cmp n` (the paper's is `cmpM1`). -/
structure Kern where
  Y : ℝ
  d0 : ℝ
  η : ℝ → ℝ
  ψ1 : ℝ → ℝ
  cmp : ℤ → ℂ

/-- The common factor of (eq:kernel), line 644: `0` if `D ∤ det(z,z')`, and otherwise, with
`t = det(z,z')/D`, `(d_0/D) 1_{d_0 ≤ D < 2d_0} η(a/Y) η(b/Y) ψ_1(t/Y)`. -/
noncomputable def env (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) * k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)
  else 0

/-- The raw term of (eq:kernel): the common factor times `1_{t = b - a}`. -/
noncomputable def PsiRaw (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) * (if det z z' / Dd = (b : ℤ) - a then 1 else 0)

/-- The comparison term of (eq:kernel): the common factor times `∫_{M_1} e(θ(t-b+a)) dθ = cmp (t-b+a)`. -/
noncomputable def PsiComp (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) * k.cmp (det z z' / Dd - b + a)

/-- (eq:kernel), line 644: `Ψ = (common factor) · {1_{t=b-a} - ∫_{M_1} e(θ(t-b+a)) dθ}`. -/
noncomputable def Psi (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) *
    ((if det z z' / Dd = (b : ℤ) - a then 1 else 0) - k.cmp (det z z' / Dd - b + a))

/-- The kernels on pairs of states `s = (z,G)`, `t = (z',G')`, with `D, a, b` of line 661. -/
noncomputable def kRaw (k : Kern) (s t : State (setup X)) : ℂ :=
  PsiRaw k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

noncomputable def kComp (k : Kern) (s t : State (setup X)) : ℂ :=
  PsiComp k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

noncomputable def kPsi (k : Kern) (s t : State (setup X)) : ℂ :=
  Psi k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)

/-- `‖x‖`, the distance from `x` to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

/-- The paper's `M_1 ⊆ T`, as a subset of `[0,1)` (line 646). -/
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}

/-- The paper's comparison coefficient `∫_{M_1} e(θ n) dθ` (line 644), Lebesgue measure on `[0,1)`. -/
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- `Dd` is an omission product of `G` (line 655): `∏ G` with one element of each `G_i` removed. -/
def IsOmission (G : Finset (Site X)) (Dd : ℕ) : Prop :=
  ∃ o : Fin X.K → Site X, (∀ i, o i ∈ G ∧ (o i).1 = i) ∧
    Dd = ∏ q ∈ G \ Finset.univ.image o, val (X := X) q

/-- The real lift `r_z = τ(w_z)/τ(z)` of the position of a state (line 650, CountDefs). -/
noncomputable def rz (s : State (setup X)) : ℝ := r_z X.W (pos s)

/-- The first test (4.14), line 655: `‖ℓ D r_z‖ > Y^{-0.7}` for `1 ≤ ℓ ≤ Y^{0.2}` and every omission
product `D ∈ [d_0, 2d_0)` of `G`. -/
def Test1 (k : Kern) (s : State (setup X)) : Prop :=
  ∀ Dd : ℕ, IsOmission X (grp s) Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * rz X s)

/-- The tuples `(p_i)_{i ∉ I}` with `p_i ∈ P_i`, as functions on `Fin K` equal to `1` on `I`. -/
def TfTuples (I : Finset (Fin X.K)) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I then ({1} : Finset ℕ) else P X i)

/-- The tuples `(p_i)_{i ∈ I \ {i_*}}` with `p_i ∈ P_i` (their products are the `Z` of line 655), as
functions on `Fin K` equal to `1` off `I \ {i_*}`. -/
def ZTuples (I : Finset (Fin X.K)) (istar : Fin X.K) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I ∧ i ≠ istar then P X i else ({1} : Finset ℕ))

/-- The second test (4.15) with (eq:sep), line 655, in its quantifier order: for every nonempty `I`, with
`i_* = max I`, there is a set `E` of tuples `(p_i)_{i ∉ I}` (depending on the state and on `I`) of weight
`∑_{x ∈ E} ∏_{i ∉ I} (p_i V_i)^{-1} ≤ exp(-w_{i_*}/4)` such that for every tuple outside `E`, with
`T_f = ∏_{i ∉ I} p_i`, and for all omission products `D, D'` of `G` and all products `Z, Z'` of one prime
from each `P_i`, `i ∈ I \ {i_*}`: `DZ ≠ D'Z' → ‖(DZ - D'Z') T_f r_z‖ ≥ 100 exp(-w_{i_*})`. -/
def Test2 (s : State (setup X)) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X (grp s) Dd → IsOmission X (grp s) Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * rz X s)

/-- Goodness (line 655): both tests hold at `r_z`. -/
def Good (k : Kern) (s : State (setup X)) : Prop := Test1 X k s ∧ Test2 X s

/-- The hypotheses on the bands that sec:dirty uses (line 640): every element of `P_i` is a prime
`> e^{w_i}`, and the bands are pairwise disjoint. -/
def BandHyp : Prop :=
  (∀ i, ∀ p ∈ X.band i, p.Prime ∧ Real.exp (X.w i) < p) ∧
  (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j))

/-- Pins: the chart of `P^1(F_5)` on three vectors; `V_i` of a two-prime band; the omission products of
a pinned `K = 1` state are its two primes; `‖·‖` on two values; `n_p = p + 1` at every site. -/
def DefsPins : Prop :=
  lineP 5 (1, 0) = none ∧ lineP 5 (2, 1) = some 2 ∧ lineP 5 (1, 2) = some 3 ∧ lineP 5 (5, 1) = some 0 ∧
  dZ (3 / 10) = 3 / 10 ∧ dZ (7 / 10) = 3 / 10 ∧
  (∀ X : Data, ∀ q : (setup X).S, n (setup X) q = val (X := X) q + 1) ∧
  (∀ X : Data, ∀ i, (X.band i = {211, 223}) → Vb X i = 1 / 211 + 1 / 223)

end Dirty


-- EngineDefs

/-!
# Frozen shared definitions for EngineDet (the paper lines 881-958)

Imports the frozen `RegDefs` (sha256 cb2fcd4e...), `CountDefs` (fa53b88b...), `DirtyGen` (dffee1ae...)
and `DirtyDefs` (760cc6d8...) by name, byte for byte. Only definitions and one closed pin proposition
`Engine.DefsPins`; no proofs.

* `Cnu ν z` : the set `𝒞` of line 904, `z` primitive with `(z_1, ν) = 1` (`Int.gcd`, so signs do not matter).
* `gE ν u c v d z` : `g E z` for `g = (u c; v d)` and `E = diag(1, -ν)` (line 904).
* `lineZ p x y` : the chart `P^1(F_p) = F_p ∪ {∞}` at residues, `none = ∞`; `Dirty.lineP p z` is
 `lineZ p z_1 z_2` by `rfl`. The guard `y = 0` keeps the junk inverse `0⁻¹ = 0` of `ZMod p` out.
* `ellP p ν u c = [νc : u] = ker(u, -νc)` (line 913); `ellSL p ν g0` is the same for `g0 ∈ SL_2(ZMod p)`.
* `M1nu L A0 Y ν = {θ ∈ [0,1) : fract(-νθ) ∈ M_1}`, the set `M_ν` of line 889 as a subset of `[0,1)`.
* `cmpNu L A0 Y ν n = ∫_{M_ν} e(θ n) dθ`, Lebesgue measure restricted to `M_ν` (line 889).
* `envNu`, `PsiRawNu`, `PsiCompNu`, `PsiNu` : the kernel `Ψ_ν` of lem:positions (v) (line 920), that is
 (eq:kernel) with `ψ_ν(u) = ψ_1(-u/ν)`, `1_{t = ν(a-b)}` and `∫_{M_ν} e(θ(t - ν(a-b)))`.
 As in `Dirty.env`, `t = det(z,z')/Dd` is integer division, used only under the guard `Dd ∣ det`, and the
 factor `d_0/Dd` is real division, so the common factor is `0` at `Dd = 0` (pinned).
* `uG D G`, `uomG D ω G`, `momentG D AAA R G` : the start vector `u_G` restricted to the list `G`, its
 model-space form and the per-list moment `M_R^{(G)}` (line 958, (eq:modelpath)).
* `Test1r X k G r`, `Test2r X G r` : the bodies of `Dirty.Test1` and `Dirty.Test2` with `grp s` replaced
 by `G` and `rz X s` by `r` (pinned by `Iff.rfl`).
Every statement that uses these assumes `ν ≠ 0`.
-/

namespace Engine

open Reg Count Dirty Matrix

/-- The set `𝒞` of line 904. -/
def Cnu (ν : ℤ) (z : Vec) : Prop := Primitive z ∧ Int.gcd z.1 ν = 1

/-- `g E z` for `g = (u c; v d)`, `E = diag(1, -ν)`. -/
def gE (ν u c v d : ℤ) (z : Vec) : Vec := (u * z.1 - ν * c * z.2, v * z.1 - ν * d * z.2)

/-- The chart of `P^1(F_p)` at residues: `[x : y] = x/y` if `y ≠ 0`, and `∞ = none` if `y = 0`. -/
def lineZ (p : ℕ) (x y : ZMod p) : Option (ZMod p) := if y = 0 then none else some (x * y⁻¹)

/-- `ℓ_p(g) = ker(u, -νc) = [νc : u]`, line 913. -/
def ellP (p : ℕ) (ν u c : ℤ) : Option (ZMod p) := lineP p (ν * c, u)

/-- `ℓ_p(g_0)` for `g_0 ∈ SL_2(F_p)`: the line `[ν g0_{01} : g0_{00}]`. -/
def ellSL (p : ℕ) (ν : ℤ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Option (ZMod p) :=
  lineZ p ((ν : ZMod p) * g0 0 1) (g0 0 0)

/-- `M_ν = {θ ∈ T : -νθ ∈ M_1}` (line 889), as a subset of `[0,1)`. -/
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}

/-- `∫_{M_ν} e(θ n) dθ`, Lebesgue measure. -/
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- The common factor of `Ψ_ν`: the body of `Dirty.env` with `ψ_1(t/Y)` replaced by
`ψ_ν(t/Y) = ψ_1(-(t/Y)/ν)` (line 889). -/
noncomputable def envNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) *
        k.ψ1 (-((((det z z' / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ)))
  else 0

/-- The raw term of `Ψ_ν`: the common factor times `1_{t = ν(a-b)}`. -/
noncomputable def PsiRawNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * (if det z z' / Dd = ν * ((a : ℤ) - b) then 1 else 0)

/-- The comparison term of `Ψ_ν`: the common factor times `∫_{M_ν} e(θ(t - ν(a-b))) dθ`. -/
noncomputable def PsiCompNu (k : Kern) (L A0 : ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * cmpNu L A0 k.Y ν (det z z' / Dd - ν * ((a : ℤ) - b))

/-- `Ψ_ν` of lem:positions (v). -/
noncomputable def PsiNu (k : Kern) (L A0 : ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  PsiRawNu k ν z z' Dd a b - PsiCompNu k L A0 ν z z' Dd a b

/-- `u_G`, line 958: the part of `bold u` on the states with list `G`. -/
noncomputable def uG (D : Setup) (G : Finset D.S) : RegBasis D → ℂ :=
  fun x => if grp x.1.1 = G then bu D x else 0

/-- `u_{ω,G} = C_G Π_ω δ_{(e_1,G)}`, the part of `u_ω` on the list `G`. -/
noncomputable def uomG (D : Setup) (ω : Omega D) (G : Finset D.S) : State D → ℂ :=
  ∑ s : State D, if pos s = D.root ∧ grp s = G then (C D : ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0

/-- `M_R^{(G)} = E_ω ⟨u_{ω,G}, (A_ω A_ω^*)^R u_{ω,G}⟩`, line 958 and (eq:modelpath). -/
noncomputable def momentG (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (R : ℕ)
    (G : Finset D.S) : ℂ :=
  (Fintype.card (Omega D) : ℂ)⁻¹ *
    ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ ((Aom D AAA ω * (Aom D AAA ω)ᴴ) ^ R *ᵥ uomG D ω G)

/-- The body of `Dirty.Test1` with `grp s` replaced by `G` and `rz X s` by `r`. -/
def Test1r (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ Dd : ℕ, IsOmission X G Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r)

/-- The body of `Dirty.Test2` with `grp s` replaced by `G` and `rz X s` by `r`. -/
def Test2r (X : Data) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X G Dd → IsOmission X G Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * r)

/-- Closed pins.
(1) `Dirty.lineP` is `lineZ` at the residues of the coordinates (`rfl`); `lineZ` at `y = 0` is `∞` for
every `x`, and `lineZ 5 3 2 = 3 · 2⁻¹ = 4`; `ellP` at one point off and one point on `p ∣ u`.
(2) `Test1`, `Test2` are `Test1r`, `Test2r` at `(grp s, rz X s)` (`Iff.rfl`).
(3) `M_{-1} = M_1 = M_ν` at `ν = ±1`, for all real `L, A0, Y` (`M_1` is symmetric under `θ ↦ -θ`).
(4) `gE` at three points (`ν = 5`, `g = (7 2; 3 1)`; `ν = 2`, `g = (3 1; 2 1)` at `e_1` and `(1,1)`).
(5) `Cnu` true at two points (one with negative entries) and false at two (one for each conjunct).
(6) In `SL_2(ZMod 3)` (24 elements), 6 = 3·2 matrices have `ellSL 3 1 g0 = ∞`.
(7) Edges at 0: the common factor `envNu` is `0` at `Dd = 0` and `0` when `Dd ∤ det`; one value with
`Dd ∣ det` that fixes `t = det/Dd` and the sign of `ψ_ν(u) = ψ_1(-u/ν)`; `cmpNu` at `n = 0` is the
Lebesgue measure of `M_ν`; `M_1` and every `M_ν` are measurable. -/
def DefsPins : Prop :=
  (∀ (p : ℕ) (z : Vec), lineP p z = lineZ p (z.1 : ZMod p) (z.2 : ZMod p)) ∧
  (∀ (p : ℕ) (x : ZMod p), lineZ p x 0 = none) ∧ lineZ 5 3 2 = some 4 ∧
  ellP 5 2 7 3 = some 3 ∧ ellP 7 2 7 3 = none ∧
  (∀ (X : Data) (k : Kern) (s : State (setup X)), Test1 X k s ↔ Test1r X k (grp s) (rz X s)) ∧
  (∀ (X : Data) (s : State (setup X)), Test2 X s ↔ Test2r X (grp s) (rz X s)) ∧
  (∀ L A0 Y : ℝ, M1nu L A0 Y (-1) = M1 L A0 Y) ∧
  (∀ L A0 Y : ℝ, M1nu L A0 Y 1 = M1 L A0 Y) ∧
  gE 5 7 2 3 1 (2, 3) = (-16, -9) ∧ gE 2 3 1 2 1 e1 = (3, 2) ∧ gE 2 3 1 2 1 (1, 1) = (1, 0) ∧
  Cnu 2 (1, 1) ∧ Cnu (-3) (-2, 5) ∧ ¬ Cnu 2 (2, 1) ∧ ¬ Cnu 3 (2, 4) ∧
  Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
  (Finset.univ.filter
      (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => ellSL 3 1 g0 = none)).card = 6 ∧
  (∀ (k : Kern) (ν : ℤ) (z z' : Vec) (a b : ℕ), envNu k ν z z' 0 a b = 0) ∧
  (∀ (k : Kern) (ν : ℤ) (a b : ℕ), envNu k ν (1, 0) (0, 3) 2 a b = 0) ∧
  envNu ⟨1, 2, fun _ => 1, id, fun _ => 0⟩ 2 (1, 0) (0, 6) 2 1 1 = -3 / 2 ∧
  (∀ (L A0 Y : ℝ) (ν : ℤ),
    cmpNu L A0 Y ν 0 = ((MeasureTheory.volume (M1nu L A0 Y ν)).toReal : ℂ)) ∧
  (∀ L A0 Y : ℝ, MeasurableSet (M1 L A0 Y)) ∧
  (∀ (L A0 Y : ℝ) (ν : ℤ), MeasurableSet (M1nu L A0 Y ν))

end Engine


-- RootDefs

/-!
# Frozen shared definitions for Root (the paper lines 928-1006)

Imports the frozen `EngineDefs` (and through it `RegDefs`, `CountDefs`, `DirtyGen`, `DirtyDefs`) by name,
byte for byte. Only definitions; no proofs.

The arithmetic side uses only the fields `K`, `J`, `band`, `w` of `X : Dirty.Data`; its `ρ`, `Zz`, `W` are
not used. Here `A` stands for `d_0 Y M` and `B` for `N'` (line 928).
-/

namespace EngineRoot

open Reg Count Dirty Engine Matrix

open Classical in
/-- The primitive integer vectors of `𝒲' = [A, 16A] × [B, 2B]` (line 928). -/
noncomputable def boxPts (A B : ℝ) : Finset Vec :=
  ((Finset.Icc ⌈A⌉ ⌊16 * A⌋) ×ˢ (Finset.Icc ⌈B⌉ ⌊2 * B⌋)).filter Primitive

/-- Arithmetic states `(P, G)` (line 928): `P ∈ 𝒲'` primitive, `G` a list with `J + 1` primes in each band,
all dividing `P_1`. -/
abbrev AState (X : Data) (A B : ℝ) : Type :=
  {x : {P : Vec // P ∈ boxPts A B} × Finset (Site X) //
    IsG (setup X) x.2 ∧ ∀ q ∈ x.2, ((val q : ℕ) : ℤ) ∣ x.1.1.1}

open Classical in
noncomputable instance instFintypeAState (X : Data) (A B : ℝ) : Fintype (AState X A B) :=
  Subtype.fintype _

/-- The position of an arithmetic state. -/
def posA {X : Data} {A B : ℝ} (x : AState X A B) : Vec := x.1.1.1

/-- The list of an arithmetic state. -/
def grpA {X : Data} {A B : ℝ} (x : AState X A B) : Finset (Site X) := x.1.2

/-- Joined lists (line 661): `|G_i ∩ G'_i| = J` for every band. -/
def JoinedG (X : Data) (G G' : Finset (Site X)) : Prop :=
  ∀ i : Fin X.K, ((G ∩ G').filter (fun q => q.1 = i)).card = X.J

/-- `D = ∏ (G ∩ G')`, `a = ∏ (G' \ G)`, `b = ∏ (G \ G')` (line 661), for lists. -/
noncomputable def DprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G ∩ G', val (X := X) q

noncomputable def aprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G' \ G, val (X := X) q

noncomputable def bprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G \ G', val (X := X) q

/-- Goodness of `(P, G)` (line 928): the two tests hold at `r_P = -ν c_P / P_1` (line 904), for a
completion `P_1 d_P - P_2 c_P = 1`. The tests depend only on `r_P` modulo 1. -/
def GoodA (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X)) : Prop :=
  ∃ cP dP : ℤ, P.1 * dP - P.2 * cP = 1 ∧
    Test1r X k G (-(ν : ℝ) * cP / P.1) ∧ Test2r X G (-(ν : ℝ) * cP / P.1)

/-- The factor `∏_i (V_i (J+1))^{-1}` of line 930 and (eq:A). -/
noncomputable def edgeC (X : Data) : ℝ := ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹

open Classical in
/-- `𝒦^raw` (line 930). -/
noncomputable def kNuRaw (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiRawNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0

open Classical in
/-- `𝒦^comp` (line 930). -/
noncomputable def kNuComp (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiCompNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0

/-- `𝒦 = 𝒦^raw - 𝒦^comp` (line 930), as a matrix on arithmetic states. -/
noncomputable def KK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y => kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y

open Classical in
/-- The indicator `1 - 1_good(x) 1_good(y)` of (eq:rootedge). -/
noncomputable def badPair (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℝ :=
  if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then 0 else 1

open Classical in
/-- `𝒜 = 1_good 𝒦 1_good` (line 930). -/
noncomputable def AAnu (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y =>
    if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then KK X k L A0 ν A B x y else 0

/-- The left side of (eq:rootmoment): `∑_{(P,G)} C_*^2 [(𝒜𝒜^*)^R]_{(P,G),(P,G)}`. -/
noncomputable def momentA (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) *
    ∑ x : AState X A B, ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x

/-- The left side of (eq:rootedge) for a kernel `κ` (`kNuRaw` or `kNuComp`). -/
noncomputable def edgeMass (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ)
    (κ : AState X A B → AState X A B → ℂ) : ℝ :=
  C (setup X) ^ 2 * ∑ x : AState X A B, ∑ y : AState X A B, ‖κ x y‖ * badPair X k ν A B x y

/-- `g E z` at the real root `(u, v, r) = (A s, B t_0, r)` (line 958): by lem:positions (ii),
`(u τ(z), v τ(z) - ν z_2 / u)` with `τ(z) = z_1 - ν r z_2`. -/
noncomputable def gEr (ν : ℤ) (A B s t0 r : ℝ) (z : Vec) : ℝ × ℝ :=
  (A * s * tau ((ν : ℝ) * r) z, B * t0 * tau ((ν : ℝ) * r) z - (ν : ℝ) * (z.2 : ℝ) / (A * s))

open Classical in
/-- The position set `𝒵` at a real root (line 958): `z ∈ 𝒞`, `|z_1|, |z_2| ≤ T` and `g E z ∈ 𝒲'`, where
`T` stands for `C_pos R d_0 Y`. -/
noncomputable def Zset (ν : ℤ) (A B T s t0 r : ℝ) : Finset Vec :=
  ((Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)).filter (fun z =>
    Cnu ν z ∧ A ≤ (gEr ν A B s t0 r z).1 ∧ (gEr ν A B s t0 r z).1 ≤ 16 * A ∧
      B ≤ (gEr ν A B s t0 r z).2 ∧ (gEr ν A B s t0 r z).2 ≤ 2 * B)

/-- `Xr` is the model data at the real root `(s, t_0, r)`: the bands of `X`, `ρ = ν r`, positions `Zset`,
and any companion choice. -/
def IsRootData (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr : Data) : Prop :=
  ∃ (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z),
    Z.points = Zset ν A B T s t0 r ∧ Xr = ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩

/-- `∑_G Re M_R^{(G)}` for the paper's model matrix (line 1008). -/
noncomputable def sumG (X : Data) (k : Kern) (R : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re

/-- The box of real roots, `[1,16] × [1,2] × [0,1)` (line 958). -/
def rootBox : Set (ℝ × ℝ × ℝ) := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Ico 0 1

end EngineRoot


-- EngineB

/-!
Frozen target B, its non-vacuity instance, and edge controls.
Definitions only. Imports the recorded EngineDefs module (n16), byte for byte.
No target proof is included; the other family audits before proof work.
-/

namespace Engine

/-- f = exp(w_1), with zero-based Fin and the equality used only for typing. -/
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))

/-- The exact band, spacing, start and scale hypotheses consumed by B. -/
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y

/-- Edge values are conclusions, not assumptions excluding the edges. -/
def BZeroPins : Prop :=
  (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1 / 3 : ℝ)) = 0 ∧
  Real.exp 0 ^ (-(1 / 3 : ℝ)) = 1 ∧
  (0 : ℝ) ^ (1 : ℝ) = 0 ∧
  (⌊Real.exp (0 : ℝ)⌋₊ : ℕ) = 1 ∧
  (⌊(0 : ℝ) ^ (1 : ℝ)⌋₊ : ℕ) = 0 ∧
  ENNReal.ofReal (-1 : ℝ) = 0 ∧
  (∀ C : ℝ, ENNReal.ofReal (C * (0 : ℝ) ^ (-(1 / 3 : ℝ))) = 0) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data) (hX : X.K = K0),
    0 < BFirst K0 hK0 X hX ∧
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) = 0 →
      BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) = 1))

/-- Uniform bad-measure target. The constants precede all varying data. -/
def B : Prop :=
  BZeroPins ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      ∀ (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern)
        (G : Finset (Dirty.Site X)),
        Reg.IsG (Dirty.setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
        MeasureTheory.volume
          {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ≤
          ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)))

/-- An omission in the scale window forces failure at zero, using Y>=1. -/
def BZeroControl : Prop :=
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (G : Finset (Dirty.Site X)),
    1 ≤ k.Y →
    (∃ Dd : ℕ, Dirty.IsOmission X G Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) →
    ¬ Test1r X k G 0

/-- Arbitrarily large admissible data at the full floor scale, with a bad point. -/
def BNonVac : Prop :=
  BZeroControl ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∀ Lstar : ℝ, ∃ (L : ℝ) (X : Dirty.Data) (hX : X.K = K0)
      (k : Dirty.Kern) (G : Finset (Dirty.Site X)),
      Lstar ≤ L ∧ X.J = ⌊L ^ κ⌋₊ ∧
      Reg.IsG (Dirty.setup X) G ∧ BHyp K0 hK0 c κ Cflat cY L X hX k ∧
      (∃ Dd : ℕ, Dirty.IsOmission X G Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) ∧
      ¬ Test1r X k G 0

end Engine


-- RootTargets461

namespace EngineRoot

open Reg Count Dirty Engine

/-- The standing hypotheses (U1), (U2), (U5), the start and the kernel, in the forms of the closed nodes. -/
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ

/-- A closed definitional pin for the parameterized RootHyp; no extra assumption. -/
def RootHypExact : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k ↔
      (BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
       Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
       (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ)

/-- R: (eq:rootmoment). -/
def R : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 < Cflat → 0 < cY → 0 < cθ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        1 ≤ R → (R : ℝ) ≤ Real.log x ^ (θ + 2 * κ) + 1 →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k R) rootBox ∧
        ‖momentA X k (Real.log x) A0 ν A B R -
            ((A * B / (Real.pi ^ 2 / 6) *
              ∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k R : ℝ) : ℂ)‖ ≤
          A * B * x ^ (-(1 / 4000 : ℝ))

/-- E: (eq:rootedge), for the raw and the comparison kernel. -/
def E : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat →
    0 < cY → 0 < cθ → (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cedge x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        edgeMass X k ν A B (kNuRaw X k ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ))) ∧
        edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ)))

end EngineRoot


-- RootEdges461

namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory

/-- Totalized integrals, powers, logarithms and the excluded R=0 edge. -/
def AnalyticEdgePins461 : Prop :=
  (∀ f : ℝ × ℝ × ℝ → ℝ, ¬ IntegrableOn f rootBox → (∫ p in rootBox, f p) = 0) ∧
  (0 : ℝ) ^ (1 / 6 : ℝ) = 0 ∧
  (0 : ℝ) ^ (-(1 / 4000 : ℝ)) = 0 ∧
  (∀ x : ℝ, x < 0 →
    x ^ (1 / 6 : ℝ) = Real.exp (Real.log x * (1 / 6 : ℝ)) * Real.cos ((1 / 6 : ℝ) * Real.pi) ∧
    x ^ (-(1 / 4000 : ℝ)) =
      Real.exp (Real.log x * (-(1 / 4000 : ℝ))) * Real.cos ((-(1 / 4000 : ℝ)) * Real.pi)) ∧
  (-1 : ℝ) ^ (1 / 6 : ℝ) = Real.cos ((1 / 6 : ℝ) * Real.pi) ∧
  (-1 : ℝ) ^ (-(1 / 4000 : ℝ)) = Real.cos ((-(1 / 4000 : ℝ)) * Real.pi) ∧
  (∀ x : ℝ, Real.log x ≤ 0 ↔ |x| ≤ 1) ∧
  Real.log (0 : ℝ) = 0 ∧ Real.log (1 : ℝ) = 0 ∧ Real.log (-1 : ℝ) = 0 ∧
  (∀ (x a : ℝ), Real.log x ≤ 0 →
    Real.log x ^ a = if Real.log x = 0 then (if a = 0 then 1 else 0)
      else Real.exp (Real.log (Real.log x) * a) * Real.cos (a * Real.pi)) ∧
  (∀ x : ℝ, Real.exp 1 ≤ x →
    0 < x ∧ 0 < Real.log x ∧ 0 < x ^ (1 / 6 : ℝ) ∧ 0 < x ^ (-(1 / 4000 : ℝ))) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Data) (hX : X.K = K0),
    BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) =
      Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) * (-(1 / 3 : ℝ))) ∧
    0 < BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ))) ∧
  (¬ 1 ≤ (0 : ℕ)) ∧ (∀ n : ℕ, 1 ≤ n → n ≠ 0)

/-- No omission of any admissible list lies in the dyadic window. -/
def NoOmissionWindow461 (X : Data) (k : Kern) : Prop :=
  ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)

/-- Exact required empty-window conclusion. Remains an explicit proof obligation. -/
def EmptyWindow461 : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B L A0 : ℝ) (n : ℕ),
    NoOmissionWindow461 X k → 1 ≤ n →
    momentA X k L A0 ν A B n = 0 ∧
    (∀ (T s t0 r : ℝ) (Xr : Data), IsRootData X ν A B T s t0 r Xr → sumG Xr k n = 0) ∧
    (∀ (T : ℝ) (Xf : ℝ → ℝ → ℝ → Data),
      (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
        IsRootData X ν A B T s t0 r (Xf s t0 r)) →
      IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n) rootBox ∧
      (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = 0)

/-- Cheap scale control: d0≤0 makes every omission window empty. -/
def EmptyScalePin461 : Prop :=
  ∀ (X : Data) (k : Kern), k.d0 ≤ 0 → NoOmissionWindow461 X k

end EngineRoot


-- RootZ

namespace EngineRoot
open Reg Count Dirty Engine

def Z : Prop :=
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
    0 ≤ r → r < 1 →
    e1 ∈ Zset ν A B T s t0 r ∧ (∀ z ∈ Zset ν A B T s t0 r, Primitive z) ∧
    (∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
        tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16) ∧
    ∀ X : Data, ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr) ∧
  (∀ (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr Xr' : Data) (k : Kern) (R : ℕ),
    IsRootData X ν A B T s t0 r Xr → IsRootData X ν A B T s t0 r Xr' → sumG Xr k R = sumG Xr' k R)

end EngineRoot


-- RootA

namespace EngineRoot
open Reg Count Dirty Engine

def A : Prop :=
  ∀ (K0 : ℕ) (κ θ A0 E0 Cflat Cmain : ℝ), 1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0))

end EngineRoot


-- EngineH

/-!
Frozen target H for EngineDet. Only statements, no proofs.
RegDefs is the byte-for-byte frozen module with SHA256
cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45.
All real powers below have explicit real exponents.
-/

namespace Engine

open Matrix

/-- The three binding inequalities, followed by closed boundary conclusions.
The type is `Type` because this is the domain of the frozen `Reg.normSq`.
No nonemptiness, invertibility, or positivity hypothesis is imposed on A or f.
-/
def H : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (A : Matrix ι ι ℂ) (f h : ι → ℂ) (R : ℕ),
    1 ≤ R →
    let B := A * Aᴴ
    -- (a), the paper 1017-1019, in the goal's standard dot product.
    (star f ⬝ᵥ (B *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ∧
    -- (b), the paper 1021.
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h) * Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) ∧
    -- (c), the principal block in the paper 1013-1015.
    (∀ S : Finset ι, (∀ i : ι, i ∉ S → f i = 0) →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ≤
        (∑ i ∈ S, ((B ^ R) i i).re) * ∑ i ∈ S, ‖f i‖ ^ 2) ∧
    -- Bases of rpow are nonnegative: these are conclusions, not premises.
    0 ≤ Reg.normSq f ∧
    0 ≤ (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ∧
    -- If the norm is zero, the moment is zero. At R=1 the norm factors are 1.
    (Reg.normSq f = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 ∧
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) = (if R = 1 then 1 else 0) ∧
      Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) = (if R = 1 then 1 else 0)) ∧
    -- Zero moment powers vanish for every allowed R, including R=1.
    ((star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 0 ∧
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) = 0)) ∧
  -- Closed scalar pins fix the R=1 exponent and the zero-power convention.
  (1 - 1 / (1 : ℝ) = 0) ∧
  ((1 - 1 / (1 : ℝ)) / 2 = 0) ∧
  ((0 : ℝ) ^ (0 : ℝ) = 1) ∧
  ((0 : ℝ) ^ (1 / (1 : ℝ)) = 0) ∧
  ((0 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 0) ∧
  -- A scale pin for the imported squared norm; no replacement definition.
  Reg.normSq (fun _ : Fin 1 => (2 : ℂ)) = 4

/-- A concrete nonvacuous instance: ι=Fin 1, A=1, f=1, R=2.
Both sides of (a) are explicitly pinned to 1 and required to be nonzero.
-/
def HNonVac : Prop :=
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let f : Fin 1 → ℂ := fun _ => 1
  let R : ℕ := 2
  let B := A * Aᴴ
  2 ≤ R ∧
  Reg.normSq f = 1 ∧
  (star f ⬝ᵥ (B *ᵥ f)).re = 1 ∧
  Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
    (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 1 ∧
  (star f ⬝ᵥ (B *ᵥ f)).re ≠ 0 ∧
  Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
    (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ≠ 0

end Engine


-- PairDefs

/-!
# Frozen shared definitions for Pairing (the paper lines 928-940, 1011-1027)

Imports, by name and byte for byte, the frozen files of the closed stages: `RootDefs`, `RootTargets461`
(`RootHyp`, `R`, `E`), `RootEdges461` (`EmptyWindow461`), `RootZ`, `RootA`, `EngineH`. Only definitions; no proofs.

The targets are stated for every function `f` on the arithmetic states with `|f| ≤ S`. The paper's `f_σ`
(eq:endpoint) is one such function with `S = L^C`; it is not needed here and is not defined.
-/

namespace EnginePair

open Reg Count Dirty Engine EngineRoot Matrix

/-- `‖f‖_*^2 = C_*^2 ∑_{(P,G)} |f(P,G)|^2` (line 930). -/
noncomputable def normStar (X : Data) {A B : ℝ} (f : AState X A B → ℂ) : ℝ :=
  C (setup X) ^ 2 * ∑ x : AState X A B, ‖f x‖ ^ 2

/-- `⟨f, M f⟩_* = C_*^2 ∑_x f(x) conj((M f)(x))` (line 930). -/
noncomputable def pairStar (X : Data) {A B : ℝ} (M : Matrix (AState X A B) (AState X A B) ℂ)
    (f : AState X A B → ℂ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) * ∑ x : AState X A B, f x * (starRingEnd ℂ) (∑ y : AState X A B, M x y * f y)

/-- The closed (eq:momentar): the exact type of the top-level audit's `AuditMomentAR.momentar`
(module `AuditOperator` / `AuditMomentAR`). -/
def MomentAR : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0))

/-- The closed statements of earlier stages that the targets may use. The top-level audit discharges them with the
audited proofs. -/
def Inputs : Prop := Engine.H ∧ EngineRoot.Z ∧ EngineRoot.EmptyWindow461 ∧ MomentAR

end EnginePair


-- PairPlanDefs

/-!
# Frozen shared definitions for the decomposition of target P (the paper lines 1011-1024)

Imports the module's frozen `PairDefs` by name. Only definitions and one closed pin proposition
`EnginePairPlan.DefsPins`; no proofs.

Here `A` stands for the paper's `d_0 Y M` and `B` for `N'` (line 928), as in `RootDefs`.

* `ivlLen k A = d0 Y / A^2`: the length of the intervals for `P_2/P_1` (line 1013; the paper's
 `1/(d_0 Y M^2) = d_0 Y/(d_0 Y M)^2`).
* `ivl k A P = ⌊(P_2/P_1)/ivlLen k A⌋`: the index `j` of the interval `I_j = [j ℓ, (j+1) ℓ)` holding
 `P_2/P_1` (line 1013). Lean's `x/0 = 0` makes `ivl = 0` when `P_1 = 0` or `ivlLen = 0`; every statement
 that uses `ivl` assumes `0 < A`, and the box has `P_1 ≥ A`.
* `restr T f`: the restriction of `f` to the states whose position lies in the set `T` (line 1013: `f_j` for
 `T = I_j`, `h_j` for the union of the intervals that can interact with `I_j`).
* `nOver X A B T`: the number `#_T` of states over the positions in `T` (line 1015, `#_j`).
* `trOver X A B T M = ∑_{posA x ∈ T} Re M(x,x)`: the paper's `tr_j` for `M = (𝒜𝒜^*)^R` (line 1013).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- The interval length `ℓ = d0 Y / A^2` (line 1013). -/
noncomputable def ivlLen (k : Kern) (A : ℝ) : ℝ := k.d0 * k.Y / A ^ 2

/-- The index `j` of the interval `[j ℓ, (j+1) ℓ)` that contains `P_2/P_1` (line 1013). -/
noncomputable def ivl (k : Kern) (A : ℝ) (P : Vec) : ℤ :=
  ⌊((P.2 : ℝ) / (P.1 : ℝ)) / ivlLen k A⌋

open Classical in
/-- The restriction of `f` to the states over the positions in `T` (line 1013). -/
noncomputable def restr {X : Data} {A B : ℝ} (T : Set Vec) (f : AState X A B → ℂ) :
    AState X A B → ℂ :=
  fun x => if posA x ∈ T then f x else 0

open Classical in
/-- `#_T`, the number of states over the positions in `T` (line 1015). -/
noncomputable def nOver (X : Data) (A B : ℝ) (T : Set Vec) : ℕ :=
  (Finset.univ.filter (fun x : AState X A B => posA x ∈ T)).card

open Classical in
/-- `tr_T M = ∑_{posA x ∈ T} Re M(x,x)` (line 1013). -/
noncomputable def trOver (X : Data) (A B : ℝ) (T : Set Vec)
    (M : Matrix (AState X A B) (AState X A B) ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), (M x x).re

/-- Closed pins.
(1) `ivlLen` at `d0 = 3`, `Y = 2`, `A = 6` is `1/6`.
(2) `ivl` there: `P = (4, 7)` has `P_2/P_1 = 7/4` and index `⌊10.5⌋ = 10`; `P = (4, -7)` has index
`⌊-10.5⌋ = -11` (floor, not truncation); `P = (7, 4)` has index `⌊24/7⌋ = 3` (the ratio is `P_2/P_1`).
(3) The junk values: `P_1 = 0` gives index `0`; `A = 0` gives `ivlLen = 0` and index `0`.
(4) `restr` is `f` for `T = univ` and `0` for `T = ∅`; `nOver` and `trOver` vanish for `T = ∅`, and
`nOver` for `T = univ` is the number of all states. -/
def DefsPins : Prop :=
  ivlLen ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 = 1 / 6 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (4, 7) = 10 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (4, -7) = -11 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (7, 4) = 3 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 6 (0, 5) = 0 ∧
  ivlLen ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 0 = 0 ∧
  ivl ⟨2, 3, fun _ => 0, fun _ => 0, fun _ => 0⟩ 0 (4, 7) = 0 ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ), restr Set.univ f = f) ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ), restr ∅ f = 0) ∧
  (∀ (X : Data) (A B : ℝ), nOver X A B ∅ = 0) ∧
  (∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ), trOver X A B ∅ M = 0) ∧
  (∀ (X : Data) (A B : ℝ), nOver X A B Set.univ = Fintype.card (AState X A B))

end EnginePairPlan


-- PairRH

/-!
# RH: two consequences of `RootHyp` used by P (the paper lines 1015, 1023; (U1), (U2), (U5))

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Disjoint bands (needed by N): under `RootHyp` (through `BHyp`: band `i` is the primes of
`(e^{w_i}, e^{c w_i}]`, `8 c w_i ≤ w_{i+1}`, `Cflat log L ≤ w_i`), with `c ≥ 2`, `Cflat > 0`, `L > 1`, a prime
fixes its site.
(b) Omission sizes (replaces the hypothesis `log d0 ≪ J L^θ` of (U2)): an omission product `D` of an admissible
list satisfies `1 ≤ D ≤ exp(K (J+1) L^θ)`, since its primes lie in the bands and `c w_i ≤ L^θ`. An omission in
the window `[d0, 2 d0)` thus gives `1/2 < d0` and `log d0 ≤ K (J+1) L^θ`.
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- RH: disjoint bands and the size of omission products, from `RootHyp`. -/
def RH : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0)
    (k : Kern),
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
    (2 ≤ c → 0 < Cflat → 1 < L → ∀ q q' : Site X, val q = val q' → q = q') ∧
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd →
      1 ≤ Dd ∧ (Dd : ℝ) ≤ Real.exp ((X.K : ℝ) * ((X.J : ℝ) + 1) * L ^ θ))

end EnginePairPlan


-- EndDefs

/-!
# Frozen definitions for Endpoint (the paper lines 889-902, 934-947, 1029-1035)

Imports the frozen `PairDefs` and `PairRH` by name. Only definitions; no proofs.

Here `M` and `N` are the paper's `M` and `N'`; at the dyadic scale `d_0 = 2^j` the box of line 928 is
`[A, 16A] × [N, 2N]` with `A = 2^j Y M`.

* `sig σ n = ∏_{p ∣ n} σ_p` (line 902).
* `fSig` : the endpoint function `f_σ(P,G) = conj σ(∏G) · α_{P_1/∏G} · conj β_{P_2}` of (eq:endpoint). The
 division is integer division; it is exact when the primes of `G` are distinct, since all divide `P_1`.
* `kAt k j` : the kernel data `k` at the scale `d_0 = 2^j`.
* `opSum` : `∑_{j<n} 2^{-j} ⟨f_σ, 𝒦 f_σ⟩_*` at `d_0 = 2^j` (line 1031).
* `Tup X`, `aval` : one prime from each band and its product (the set `A_T` of the paper).
* `wAB a b` : the probability `w(a,b)` of line 1031, written out: in each band, `J` ordered draws with
 probabilities `1/(p V_i)` are distinct and avoid `a_i`, `b_i`.
* `Hnu`, `Dterm`, `Dprim` : `H_ν(t;a,b)` and `𝒟(a,b)` of lines 889-891, with `t = bmk - ars`. `Dprim` is
 the paper's `𝒟(a,b)` with the sums over `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`, keeping only the terms with
 `gcd(m,s) = gcd(r,k) = 1` (primitive positions, line 947). The full `𝒟(a,b)` is not defined here.
* `pairSum` : `∏_i V_i^{-2} ∑_{(a,b)=1} σ(a) conj σ(b) w(a,b) 𝒟'(a,b)` with `𝒟' = Dprim` (line 1031).
* `KBound` : the operator bound of the top-level audit's `AuditOperator.kbound` (module `AuditOperator` / `AuditMomentAR`).
-/

namespace EngineEnd

open Reg Count Dirty Engine EngineRoot EnginePair

/-- `σ(n) = ∏_{p ∣ n} σ_p` (line 902). -/
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p

/-- `∏ G`. -/
noncomputable def prodG (X : Data) (G : Finset (Site X)) : ℕ := ∏ q ∈ G, val (X := X) q

/-- The endpoint function of (eq:endpoint). -/
noncomputable def fSig (X : Data) (A B : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (x : AState X A B) : ℂ :=
  (starRingEnd ℂ) (sig σ (prodG X (grpA x))) * α ((posA x).1 / (prodG X (grpA x) : ℤ)) *
    (starRingEnd ℂ) (β (posA x).2)

/-- The kernel data at the dyadic scale `d_0 = 2^j`. -/
def kAt (k : Kern) (j : ℕ) : Kern := ⟨k.Y, 2 ^ j, k.η, k.ψ1, k.cmp⟩

/-- `∑_{j<n} 2^{-j} ⟨f_σ, 𝒦 f_σ⟩_*` at `d_0 = 2^j` (line 1031). -/
noncomputable def opSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ)
    (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
    pairStar X (KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N) (fSig X (2 ^ j * k.Y * M) N σ α β)

/-- One prime from each band. -/
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

/-- `a = ∏_i a_i`. -/
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1

/-- `w(a,b)` (line 1031). -/
noncomputable def wAB (X : Data) (a b : Tup X) : ℝ :=
  ∏ i : Fin X.K, (Vb X i ^ X.J)⁻¹ * (X.J.factorial : ℝ) *
    ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J, ∏ p ∈ S, (1 : ℝ) / p

/-- `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ` (line 889). -/
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))

/-- One term of `𝒟(a,b)` (line 891), `t = bmk - ars`. -/
noncomputable def Dterm (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ) (m kk r s : ℤ) : ℂ :=
  α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
    ((if (b : ℤ) * m * kk - a * r * s = ν * ((a : ℤ) - b) then 1 else 0) -
      Hnu k L A0 ν ((b : ℤ) * m * kk - a * r * s) a b)

/-- `𝒟(a,b)` restricted to primitive positions: `gcd(m,s) = gcd(r,k) = 1` (line 947). -/
noncomputable def Dprim (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N : ℝ) (a b : ℕ) : ℂ :=
  ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0

/-- `∏_i V_i^{-2} ∑_{(a,b)=1} σ(a) conj σ(b) w(a,b) 𝒟'(a,b)` (line 1031), with `𝒟' = Dprim`. -/
noncomputable def pairSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * (wAB X a b : ℂ) *
          Dprim k L A0 ν α β M N (aval a) (aval b)
      else 0

/-- The closed operator bound: the exact type of the top-level audit's `AuditOperator.kbound`. -/
def KBound : Prop :=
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

/-- The closed statements of earlier stages that the targets may use. The top-level audit discharges them with the
audited proofs (`AuditOperator.kbound`, `AuditPair.n32`). -/
def Inputs : Prop := KBound ∧ EnginePairPlan.RH

end EngineEnd


-- HeadDefs

/-!
# Frozen definitions for Headline (the paper lines 881-902, 947, 1029-1037)

Imports the frozen `EndDefs` by name. Only definitions; no proofs.

Here `M`, `N` are the paper's `M`, `N'`, and `ξ : ℕ → ℂ` is given on primes; `ξ(a) = sig ξ a` (line 883,
`ξ` multiplicative on `A_T`).

* `rawQ ν a b m kk r s` : the condition `(mk+ν)/a = (rs+ν)/b ∈ ℕ` of line 883, as
 `∃ h > 0, mk + ν = ah ∧ rs + ν = bh`.
* `QXi` : `Q_Y^ξ` of line 883, with the sums over `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`.
* `QMaj` : `Q_Y^{ξ,maj}` of line 892, over all `a, b`, with `H_ν(bmk - ars; a, b)`.
* `Dfull` : the paper's `𝒟(a,b)` of line 894 (no primitivity restriction; `EngineEnd.Dprim` has it).
* `copSum τ` : `∏ V_i^{-2} ∑_{(a,b)=1} τ(a) conj τ(b) 𝒟(a,b)` (line 898), for `τ = ξ` or `τ = σ`.
* `gcdSum` : the terms of `Q_Y^ξ - Q_Y^{ξ,maj}` with `(a,b) > 1`.
* `OBodyIn`, `WIn` : the exact texts of the audited `EngineEnd.OBody` and `EngineEnd.W`.
-/

namespace EngineHead

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `(mk+ν)/a = (rs+ν)/b ∈ ℕ` (line 883). -/
def rawQ (ν : ℤ) (a b : ℕ) (m kk r s : ℤ) : Prop :=
  ∃ h : ℤ, 0 < h ∧ m * kk + ν = a * h ∧ r * s + ν = b * h

open Classical in
/-- `Q_Y^ξ` (line 883). -/
noncomputable def QXi (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0

/-- `Q_Y^{ξ,maj}` (line 892), over all `a, b`. -/
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)

/-- The paper's `𝒟(a,b)` (line 894), all `m, k, r, s`. -/
noncomputable def Dfull (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N : ℝ) (a b : ℕ) : ℂ :=
  ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        Dterm k L A0 ν α β a b m kk r s

/-- `∏ V_i^{-2} ∑_{(a,b)=1} τ(a) conj τ(b) 𝒟(a,b)` (line 898). -/
noncomputable def copSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (τ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig τ (aval a) * (starRingEnd ℂ) (sig τ (aval b)) * Dfull k L A0 ν α β M N (aval a) (aval b)
      else 0

open Classical in
/-- The terms of `Q_Y^ξ - Q_Y^{ξ,maj}` with `(a,b) > 1`. -/
noncomputable def gcdSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then 0 else
        sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                ((if rawQ ν (aval a) (aval b) m kk r s then 1 else 0) -
                  Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b))

/-- The exact text of the audited `EngineEnd.W`. -/
def WIn : Prop :=
  ∀ (X : Data) (a b : Tup X),
    0 ≤ wAB X a b ∧ wAB X a b ≤ 1 ∧
    1 - wAB X a b ≤ ∑ i : Fin X.K,
      ((X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2)

/-- The exact text of the audited `EngineEnd.OBody`. -/
def OBodyIn : Prop :=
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

/-- The closed statements of Endpoint that the targets may use. The top-level audit discharges them with the
audited proofs (`AuditEndpoint.obody`, `AuditEndpoint.w`). -/
def Inputs : Prop := OBodyIn ∧ WIn

end EngineHead


-- HeadTargets

/-!
# Target shapes for Headline (the paper lines 881-902, 947, 1029-1037)

`Split` is exact. `H := Inputs → HBody` is the display of line 1037 with explicit error terms.
-/

namespace EngineHead

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- Split (line 885-898, the exact part of (eq:split-maj)): `Q^ξ - Q^{ξ,maj}` is the coprime sum of the full
`𝒟(a,b)` plus the terms with `(a,b) > 1`. For coprime `a, b` the condition of line 883 is
`bmk - ars = ν(a-b)`; positivity of the common quotient uses `|ν| < MN` on the supports. -/
def Split : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    0 < M → 0 < N → (|ν| : ℝ) < M * N →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ)) → (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) →
    QXi X k ν M N ξ α β - QMaj X k L A0 ν M N ξ α β =
      copSum X k L A0 ν M N ξ α β + gcdSum X k L A0 ν M N ξ α β

/-- HBody (line 1037): `Q_Y^ξ - Q_Y^{ξ,maj} ≪ XY (S_α S_β)^2 L (L^{-E0} + L^{3A0+3} f^{-1/3} + x^{-1/4000})`.
Beyond the hypotheses of `OBodyIn`: a lower bound `v0` for the `V_i` (U1), `MN ≤ x^2`, `x^{1/6} ≤ M`,
`ξ` in the unit disc on primes, and `β` supported on `Z`-sifted integers, `Z = exp(L^{1-κ})`. The number of
dyadic scales is not a parameter here. -/
def HBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- H: `HBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def H : Prop := Inputs → HBody

end EngineHead


-- MsDefs

/-!
# lem:mstt and lem:mellin (Mellin; the paper lines 847-879). Definitions.

Four named inputs (not proved here). The first two are verbatim transcriptions of published theorems; the third
is verbatim except that the range `x ≥ 2` is supplied here; the fourth is a weakening of a display that its source
introduces with "it may be shown":

* `KhaleZF`: [Khale, Theorem 1.1] (arXiv:2210.06457v1; Q. J. Math. 75 (2024)): for `q ≥ 3` and any Dirichlet
 character `χ` modulo `q`, primitive or not, `L(σ + it, χ) ≠ 0` for
 `σ ≥ 1 - 1/(10.5 log q + 61.5 (log|t|)^{2/3} (log log|t|)^{1/3})` and `|t| ≥ 10`.
* `FordHurwitz`: [Ford, Theorem 1], second inequality (arXiv:1910.08209):
 `|ζ(σ + it, u) - u^{-s}| ≤ 76.2 t^{4.45 (1-σ)^{3/2}} log^{2/3} t` for `0 < u ≤ 1`, `t ≥ 3`, `1/2 ≤ σ ≤ 1`,
 with `s = σ + it`. Mathlib's `hurwitzZeta (u : UnitAddCircle)` is the classical `ζ(s, u)` for `0 < u ≤ 1`.
* `SWIK`: [Iwaniec–Kowalski, Corollary 5.29, (5.80)]: for any primitive Dirichlet character `χ` modulo `q > 2`,
 `∑_{n ≤ x} χ(n) μ(n) ≪ √q x (log x)^{-A}` for any `A > 0`, the implied constant depending only on `A`
 (ineffective). IK print the range `x ≥ 2` for (5.77)-(5.78) only; it is supplied here for (5.80). The paper cites it
 at line 857. It is also implied by [Montgomery–Vaughan, §11.3.1, Exercise 8], which the book poses without proof.
* `MuPNT`: the prime number theorem for `μ` with a power-of-log saving, `∑_{n ≤ x} μ(n) ≪_A x (log x)^{-A}`
 for `x ≥ 2`; a weakening of [Montgomery–Vaughan, (6.17)], `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`, which the
 book introduces with "it may be shown" after the proof of its Theorem 6.9 (the method with `1/ζ` in place
 of `ζ'/ζ`). The paper cites it at line 857. The target `MuKF` asks for it from `KhaleZF` and `FordHurwitz`.

And the objects of the two lemmas:

* `RZ Z d`: `R_Z(d) = 1_{P^-(d) > Z}` (line 576): `1` if every prime factor of `d` exceeds `Z`, else `0`.
* `MsttBody`: lem:mstt (lines 849-854).
* `MellinBody`: lem:mellin (lines 870-875), with `Z = exp(L^{1-κ})`, `L = log x` (lines 214, 837).
-/

namespace ArcsMS

open Complex Finset

/-- [Khale, Theorem 1.1], verbatim. -/
def KhaleZF : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → ∀ σ t : ℝ, 10 ≤ |t| →
    1 - 1 / (10.5 * Real.log q + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I) ≠ 0

/-- [Ford, Theorem 1], second inequality, verbatim (`A = 76.2`, `B = 4.45`). -/
def FordHurwitz : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
        (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- [Iwaniec–Kowalski, Corollary 5.29, (5.80)]: for every `A > 0` one constant `C` serves every primitive
character modulo every `q > 2` and every `x ≥ 2`. -/
def SWIK : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * Real.sqrt q * x * Real.log x ^ (-A)

/-- The prime number theorem for `μ` with saving `(log x)^{-A}` for every `A`. -/
def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

/-- `R_Z(d) = 1_{P^-(d) > Z}` (line 576). `RZ Z 1 = 1`. -/
noncomputable def RZ (Z : ℝ) (d : ℕ) : ℝ :=
  if ∀ p ∈ d.primeFactors, Z < (p : ℝ) then 1 else 0

/-- lem:mstt (lines 849-854): for fixed `0 < α ≤ 1`, `A > 0`, large `X`, every character `χ` of modulus
`q ≤ (log X)^A`, every `|t| ≤ X` and every interval `I ⊂ [X^α, 2X^α]`,
`∑_{ℓ ∈ I} μ(ℓ) χ(ℓ) ℓ^{-1/2-it} ≪_{α,A} X^{α/2} (log X)^{-A}`. The integers of an interval in
`[X^α, 2X^α]` are those of a closed real interval `[a, b]` with `X^α ≤ a`, `b ≤ 2X^α`. -/
def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)

/-- lem:mellin (lines 870-875): for fixed `δ, B, C > 0`, `0 < κ < 1` and `A > 0`, large `x`,
`x^δ ≤ D ≤ 2x`, an interval `I ⊂ [D, 2D]`, a character `χ` of modulus `q ≤ L^B` and `|t| ≤ x^C`,
`|∑_{d ∈ I} μ(d) R_Z(d) χ(d) d^{it}| ≪ D L^{-A}`, where `L = log x` and `Z = exp(L^{1-κ})`. -/
def MellinBody : Prop :=
  ∀ δ B C κ A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < κ → κ < 1 → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → D ≤ 2 * x → ∀ a b : ℝ, D ≤ a → b ≤ 2 * D →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (RZ (Real.exp (Real.log x ^ (1 - κ))) d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * D * Real.log x ^ (-A)

end ArcsMS


-- MsTargets

/-! Target shapes of Mellin. Statements only. -/

namespace ArcsMS

/-- Mstt: lem:mstt (lines 849-868) from the four named inputs. -/
def Mstt : Prop := KhaleZF → FordHurwitz → SWIK → MuPNT → MsttBody

/-- Mellin: lem:mellin (lines 870-879) from lem:mstt. -/
def Mellin : Prop := MsttBody → MellinBody

/-- MuKF: `MuPNT` from Khale's and Ford's theorems, which removes it as a named input. -/
def MuKF : Prop := KhaleZF → FordHurwitz → MuPNT

end ArcsMS


-- MvDefs

/-!
# Dirichlet polynomials (MeanValue; the paper lines 1062-1065, 1102-1113). Definitions only.

`dpoly N a t = ∑_{1 ≤ n ≤ N} a_n n^{it}`, with `n^{it}` the complex power `(n : ℂ) ^ ((t : ℂ) * Complex.I)`.
`Ps P Pset v t = P^{-1} ∑_{p ∈ Pset} v_p p^{it}` is the prime polynomial of lem:sparse; the character `χ(p)` of
the paper is absorbed in `v_p` (only `|v_p χ(p)| ≤ 1` is used).
-/

namespace ArcsMV

/-- `∑_{1 ≤ n ≤ N} a_n n^{it}`. -/
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- `P^{-1} ∑_{p ∈ Pset} v_p p^{it}` (lem:sparse). -/
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsMV


-- MvTargets

/-! Target shapes of MeanValue. Statements only. -/

namespace ArcsMV

/-- MV (lines 1062, 1111): the mean value theorem for Dirichlet polynomials, in the form
`∫_{T0}^{T0+T} |∑_{n ≤ N} a_n n^{it}|² dt ≤ (T + 4 N (1 + log N)) ∑ |a_n|²`. -/
def MV : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ), 0 ≤ T →
    (∫ t in T0..(T0 + T), ‖dpoly N a t‖ ^ 2) ≤
      (T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- MVpts (line 1111): at points of `[T0, T0 + T]` with pairwise distances at least `1`,
`∑_r |∑_{n ≤ N} a_n n^{i t_r}|² ≤ (T + 1 + 4 N (1 + log N)) (1 + 2 log N) ∑ |a_n|²`. -/
def MVpts : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ) (pts : Finset ℝ), 0 ≤ T →
    (∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T) →
    (∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) →
    (∑ t ∈ pts, ‖dpoly N a t‖ ^ 2) ≤
      (T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- SparseCount (lem:sparse, first claim, lines 1104-1113): for large `x`, with `L = log x`, the number of
intervals `[n, n+1)` that meet `{t : |t| ≤ X L^B, |P_s(t+u)| > L^{-A_s}}` is at most
`exp((2 A_s + 2) L / C_♭)`, uniformly in `u`, `Pset ⊂ [P, 2P)` and `|v_p| ≤ 1`, when `2P ≥ L^{C_♭}`,
`log P ≤ L^ϑ` and `X ≤ cX x`. -/
def SparseCount : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (S : Finset ℤ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (S.card : ℝ) ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)

end ArcsMV


-- ZsDefs

/-!
# lem:zetasum and the second claim of lem:sparse (ZetaSum; the paper lines 1085-1122). Definitions.

* `FordZeta`: the first inequality of [Ford, Theorem 1] (arXiv:1910.08209), verbatim:
 `|ζ(σ + it)| ≤ 76.2 t^{4.45 (1-σ)^{3/2}} log^{2/3} t` for `t ≥ 3`, `1/2 ≤ σ ≤ 1`. A named input, not proved here.
* `ZAt δ C0 c C x0`: the bound of lem:zetasum with explicit constants.
-/

namespace ArcsZS

open ArcsMV

/-- [Ford, Theorem 1], first inequality, verbatim (`A = 76.2`, `B = 4.45`). -/
def FordZeta : Prop :=
  ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)

/-- lem:zetasum with explicit constants: for `x ≥ x0`, `N ≥ x^δ`, `1 ≤ |u| ≤ x^{C0}` and `N ≤ a`, `b ≤ 2N`,
`|∑_{a ≤ n ≤ b} n^{iu}| ≤ C (N/|u| + N^{1-c})`. -/
def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))

end ArcsZS


-- ZsTargets

/-! Target shapes of ZetaSum. Statements only. -/

namespace ArcsZS

open ArcsMV

/-- lem:zetasum (lines 1085-1098): for fixed `δ, C0 > 0` there are `c > 0`, `C`, `x0` with `ZAt δ C0 c C x0`. -/
def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0

/-- Z: lem:zetasum from Ford's theorem. -/
def Z : Prop := FordZeta → ZBody

/-- The second claim of lem:sparse (lines 1104-1107, 1117-1121), for any constants `cz, Cz, x1` of lem:zetasum
at `δ = 1/6`, `C0 = 2`, under `C_♭ ≥ 6 (2 A_s + 2)/cz`: for the family `S` of `SparseCount` and any points
`τ_n ∈ [n, n+1]`, `∑_{n ∈ S} |N_β(τ_n)|² ≤ K L^{2 C_β + 1}`, where `N_β(t) = N'^{-1} ∑_k β_k k^{it}`, `β` is
supported in `(N', 2N']`, `N' ≥ x^{1/6}` and `|β_k| ≤ L^{C_β}`. The character `χ'` is absorbed in `β`. -/
def S2Body : Prop :=
  ∀ (cz Cz x1 : ℝ), 0 < cz → ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (As B ϑ Cb Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 0 ≤ Cb → 0 < cX →
    1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u N' : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (β : ℕ → ℂ) (S : Finset ℤ) (τ : ℤ → ℝ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        x ^ (1 / 6 : ℝ) ≤ N' →
        (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
        (∀ k : ℕ, ‖β k‖ ≤ Real.log x ^ Cb) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1) →
        (∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) ≤ K * Real.log x ^ (2 * Cb + 1)

/-- S2: the second claim of lem:sparse from the closed first claim. -/
def S2 : Prop := SparseCount → S2Body

end ArcsZS


-- ArcL2Defs

/-!
# eq:mvmaj and the reduced eq:arcL2 (ArcL2; the paper lines 1062-1066, 1075-1081). Definitions.

Imports the frozen `MsTargets` (namespace `ArcsMS`: `RZ`, `MellinBody`; through it `MsDefs`) and `ZsTargets`
(namespace `ArcsZS`: `ZBody`, `S2Body`; through it `ZsDefs`, `MvTargets`, `MvDefs`: `ArcsMV.dpoly`,
`ArcsMV.Ps`, `ArcsMV.MV`). Only definitions; no proofs.

With `L = log x`, `Z = exp(L^{1-κ})` and `U = x^{1/5}` (line 214; `Z` as in `ArcsMS.MellinBody`):

* `sPart Z n`: the `Z`-smooth part `s(n) = ∏_{p ∣ n, p ≤ Z} p^{v_p(n)}` (line 821); `rPart Z n = n / sPart Z n`,
 the rough part `r(n)`. A prime `p = Z` is smooth, so `r(n)` has only primes `> Z`, as `ArcsMS.RZ` requires.
* `Adm x κ M α`: `α` is admissible (lines 821-826): on a subinterval `(M1, M2]` of `(M, 2M]`,
 `α_m = m^{iv} g0(s(m)) μ(r(m)) 1_{r(m) > U}` for some `|v| ≤ x` and `g0 : ℕ → 𝔻`, and `α_m = 0` otherwise.
 Every integer subinterval of `(M, 2M]` is of the form `(M1, M2]`. `α : ℤ → ℂ`, as in `EngineHead.QMaj`.
* `Mal M q s0 χ α t = M^{-1} ∑_{s0 ∣ m, (m/s0, q) = 1} α_m χ(m/s0) m^{it}` (line 1055, `M_α^{(s_0)}`), written
 as `M^{-1} dpoly ⌊2M⌋ c t` with the frozen `ArcsMV.dpoly`.
* `Nbe N q χ β t = N^{-1} ∑_k β_k χ(k) k^{it}` (line 1055, `N_β`; `N` is the paper's `N'`), written as
 `N^{-1} dpoly ⌊2N⌋ (k ↦ β_k χ(k)) t`, the polynomial of `ArcsZS.S2Body` with the character absorbed in `β`.
-/

namespace ArcsAL

open Complex

/-- The `Z`-smooth part `s(n) = ∏_{p ∣ n, p ≤ Z} p^{v_p(n)}`. `sPart Z 0 = 1`. -/
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p

/-- The rough part `r(n) = n / s(n)`. -/
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n

/-- Admissible coefficients (lines 821-826), with `Z = exp((log x)^{1-κ})` and `U = x^{1/5}`. -/
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0

/-- `M_α^{(s_0)}(t) = M^{-1} ∑_{s0 ∣ m, (m/s0, q) = 1} α_m χ(m/s0) m^{it}` (line 1055). -/
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t

/-- `N_β(t) = N^{-1} ∑_k β_k χ(k) k^{it}` (line 1055). -/
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

end ArcsAL


-- EngAsmDefs

/-!
# Frozen definitions for Engine (the paper lines 829-835 and 881-883; sec:amp, lines 208-216)

Imports the frozen `HeadTargets` (Headline) and `ArcL2Defs` (ArcL2) by name. Only
definitions; no proofs. `M`, `N` are the paper's `M`, `N'`; `ξ : ℕ → ℂ` is given on primes and
`ξ(a) = sig ξ (aval a)`; `L = log x`; `Z = exp(L^{1-κ})`.

* `EngSum` : the left side of Theorem thm:engine (line 833),
 `∑_h γ(h) ∑_{a ∈ A_T} ξ(a) ∑_{mk+ν=ah} α_m β_k`, with `1 ≤ m ≤ 2M`, `1 ≤ k ≤ 2N`. The sum over `h` is
 over all integers: a pair `(m, k)` contributes `γ((mk+ν)/a)` when `a ∣ mk+ν`.
* `EngineBody` : Theorem thm:engine. The `K_0` bands of `T`, relabelled `1..K_0` (line 837), are the bands of
 `X`: band `i` is the primes of `(e^{w_i}, e^{c w_i}]`, with `w_{i+1} ≥ 8c w_i` (U5),
 `C_♭ log L ≤ w_i` and `c w_i ≤ L^ϑ`. `K_0` is chosen first, then `C_♭0`; the statement is for every
 `C_♭ ≥ C_♭0`; `ν` comes after; `Ch` and `x0` after `ν`.
* `MajBodyIn` : the exact text of the audited bound for `Q_Y^{ξ,maj}` (MajArcs, `MajBody` over the
 original names).
* `VIn` : `V_i ≍_c 1` on the paper's bands (U1), the audited V1 and V3 of Mertens.
* `EngAsm` : the target. The top-level audit discharges the three hypotheses with the audited proofs.
-/

namespace EngineAsm

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

open Classical in
/-- The left side of Theorem thm:engine (line 833). -/
noncomputable def EngSum (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0

/-- Theorem thm:engine (lines 829-835). -/
def EngineBody : Prop :=
  ∀ (c κ θ C D cX : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
          (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
          (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
          (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
          x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          Adm x κ M α →
          (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
          (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
          ‖EngSum X ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)

/-- The exact text of the audited bound for `Q_Y^{ξ,maj}` (line 1081). -/
def MajBodyIn : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)

/-- (U1): on the paper's bands `V_i ≍_c 1`, for `w_i` large. -/
def VIn : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 v1 W0 : ℝ, 0 < v0 ∧ ∀ (X : Data) (i : Fin X.K),
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) →
    W0 ≤ X.w i → v0 ≤ Vb X i ∧ Vb X i ≤ v1

/-- The target: Theorem thm:engine from the bound for `Q - Q^maj` (HBody), the bound for `Q^maj` and (U1). -/
def EngAsm : Prop := EngineHead.HBody → MajBodyIn → VIn → EngineBody

end EngineAsm


-- TypeIDefs

/-!
# Frozen definitions for TypeI (the paper, sec:typeI, lines 511-549; (eq:bilinear), lines 235-238)

Imports the frozen `DirtyDefs` (Dirty) by name, for `Dirty.Data`, `Dirty.P` (the primes of a band) and
`Dirty.Vb` (`V_i = ∑_{p ∈ P_i} 1/p`). Only definitions; no proofs.

The `K_0` bands of `T`, relabelled `1..K_0` (line 837), are the bands of `X`, as in the frozen statement of
Theorem thm:engine. `A_T` is the set of products of one prime from each band: a tuple is an element of
`(i : Fin X.K) → {p // p ∈ P X i}` (this is `EngineEnd.Tup X`, and `av` is `EngineEnd.aval`, by `rfl`).
`L = log x`, `Q = ⌊x^{9/20}⌋` (line 214), `f` is the paper's `𝔣` (every band prime exceeds it), and the
interval `I ⊂ [1, 4𝔞x]` (line 517) is the set of integers `lo ≤ N ≤ hi` with `1 ≤ lo`, `hi ≤ cA·x`.

* `Fb` : the bilinear form (eq:bilinear), `𝔉(N) = ∑_{ah = N, a ∈ A_T} ξ(a) γ(h)`, for arbitrary `ξ`, `γ`
 (line 513: "not necessarily multiplicative").
* `Bands` : what sec:typeI uses of the bands: they are pairwise disjoint sets of primes, each prime `p` has
 `f < p ≤ exp(L^ϑ)` with `1 ≤ f`.
* `ApBody` : (eq:ap), lines 514-517. The paper has `y ≤ Q`; the hypothesis that no band prime divides `ν` is
 the paper's standing assumption `𝔣 > 𝔞|ν|` (line 239).
* `LsBody` : Lemma lem:ls, lines 519-524.
* `Vr` : `V_r(N) = ∑_{y : r ∣ y, (y, N) = 1} W_y / φ(y)` (line 540); `W` is supported on `y ≤ Q`.
* `TypeIBody` : Lemma lem:typeI, lines 535-541. `tau k` is the `k`-fold divisor function `τ_k`, the paper's
 `τ_C`, and the weight is `|W_y| ≤ τ_k(y) L^k`. The exponent `C2` is chosen after `k` and before `K_0`.
-/

namespace TypeI

open Dirty Finset

/-- `a = ∏_i a_i` for a tuple `a` (one prime from each band). -/
def av {X : Data} (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : ℕ := ∏ i, (a i).1

/-- The bilinear form (eq:bilinear): `𝔉(N) = ∑_{a ∈ A_T, a ∣ N} ξ(a) γ(N/a)`. -/
noncomputable def Fb (X : Data) (ξ γ : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, if av a ∣ N then ξ (av a) * γ (N / av a) else 0

/-- The bands: pairwise disjoint, and `f < p ≤ exp(L^ϑ)` for every band prime, `1 ≤ f`. -/
def Bands (X : Data) (x θ f : ℝ) : Prop :=
  1 ≤ f ∧ (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) ∧
    ∀ i : Fin X.K, ∀ p ∈ P X i, f < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (Real.log x ^ θ)

/-- The `k`-fold divisor function `τ_k`. -/
def tau (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n

/-- (eq:ap), lines 514-517: `∑_{N ≤ 4𝔞x, N ≡ ν (y)} |𝔉(N)| ≪_{K_0} x/y` for `y ≤ Q`. -/
def ApBody : Prop :=
  ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA → ν ≠ 0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ) (ξ γ : ℕ → ℂ) (y : ℕ),
      Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
      (∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) →
      (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
      ∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖ ≤ C * x / y

/-- Lemma lem:ls, lines 519-524: for `R ≥ 1`,
`∑_{y ≤ Q} φ(y)^{-1} ∑_{χ mod y, cond χ ∈ (R, 2R]} |∑_{N ∈ I} 𝔉(N) χ(N)| ≪ x L^3 (R^{-1} + 𝔣^{-1/2})`.
The modulus is `y = j + 1`, `j < Q`. -/
def LsBody : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
      Bands X x θ f → 1 ≤ R → (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
      ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
        C * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))

/-- `V_r(N) = ∑_{y ≤ Q, r ∣ y, (y, N) = 1} W_y / φ(y)` (line 540). -/
noncomputable def Vr (Q : ℕ) (W : ℕ → ℂ) (r N : ℕ) : ℂ :=
  ∑ y ∈ (Icc 1 Q).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N), W y / ((y.totient : ℝ) : ℂ)

/-- The left side of Lemma lem:typeI: `∑_{y ≤ Q} W_y ∑_{N ∈ I, N ≡ ν (y)} 𝔉(N)`. -/
noncomputable def TLeft (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 Q, W y *
    ∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), Fb X ξ γ N

open Classical in
/-- The main term of Lemma lem:typeI:
`∑_{r ≤ R_0} ∑*_{ψ mod r} ψ̄(ν) ∑_{N ∈ I} 𝔉(N) ψ(N) V_r(N)`. The modulus is `r = j + 1`, `j < ⌊R_0⌋`. -/
noncomputable def TMain (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) (R0 : ℝ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod (j + 1)) * Vr Q W (j + 1) N

/-- Lemma lem:typeI, lines 535-541. -/
def TypeIBody : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C2 : ℝ,
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA → ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (f R0 : ℝ) (ξ γ W : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          1 ≤ R0 → R0 ≤ f ^ (1 / 10 : ℝ) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
          (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
          (∀ y : ℕ, ‖W y‖ ≤ (tau k y : ℝ) * Real.log x ^ (k : ℝ)) →
          ‖TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi -
              TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi R0‖ ≤
            C * x * Real.log x ^ C2 * R0 ^ (-(1 / 3 : ℝ))

end TypeI


-- RoughDefs

/-!
# Frozen definitions for Rough (the paper, Lemma lem:rough, lines 551-569)

Imports the frozen `MsDefs` (Mellin) by name, for `ArcsMS.RZ` (`R_Z(d) = 1_{P^-(d) > Z}`) and the named
input `ArcsMS.MuPNT` (`∑_{n ≤ x} μ(n) ≪_A x (log x)^{-A}`), which Mellin proved from its two analytic
inputs (`MuKF`). Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`, `U = x^{1/5}` (line 214).

* `Dsum`, `Esum` : `D(N) = ∑_{d ≤ U, P^-(d) > Z, (d,N) = 1} μ(d)/φ(d)` and
 `E(N) = -∑_{d ≤ U, P^-(d) > Z, (d,N) = 1} μ(d) log d / φ(d)` (line 553).
* `cZ Z = ∏_{p ≤ Z} p/(p-1)`.
* `MuVP` : the prime number theorem for `μ` with the classical error term, `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`
 ([Montgomery–Vaughan, (6.17)]). A named input; the paper's "By the prime number theorem" (line 565).
* `RoughBody` : Lemma lem:rough as printed (lines 556-558): uniformly in `1 ≤ N ≤ cA·x` (the paper has `4𝔞x`),
 `D(N) ≪ L exp(-L^κ/50)` and `E(N) = ∏_{p ≤ Z} p/(p-1) (1 + O(L/Z)) + O(L² exp(-L^κ/50))`, for `0 < κ < 1/2`.
* `RoughABody` : the weaker form that the paper's two uses of the lemma (lines 590-593 and 618-635) need, where
 `R_0` is a power of `L`: for every `A`, `D(N) ≪_A L^{-A}` and
 `E(N) = ∏_{p ≤ Z} p/(p-1) (1 + O(L/Z)) + O_A(L^{-A})`, for `0 < κ < 1`.
* `Main := MuVP → RoughBody` and `MainA := ArcsMS.MuPNT → RoughABody` : the targets.
-/

namespace Rough

open Finset

/-- `Z = exp((log x)^{1-κ})`. -/
noncomputable def Zc (x κ : ℝ) : ℝ := Real.exp (Real.log x ^ (1 - κ))

/-- `D(N)` (line 553), with `U = x^{1/5}`. -/
noncomputable def Dsum (x κ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
    ArcsMS.RZ (Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ)

/-- `E(N)` (line 553). -/
noncomputable def Esum (x κ : ℝ) (N : ℕ) : ℝ :=
  -∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
    ArcsMS.RZ (Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)

/-- `∏_{p ≤ Z} p/(p-1)`. -/
noncomputable def cZ (Z : ℝ) : ℝ := ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

/-- [Montgomery–Vaughan, (6.17)]: `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`. -/
def MuVP : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- Lemma lem:rough as printed (lines 556-558). -/
def RoughBody : Prop :=
  ∀ κ cA : ℝ, 0 < κ → κ < 1 / 2 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
    |Dsum x κ N| ≤ C * Real.log x * Real.exp (-(Real.log x ^ κ) / 50) ∧
    |Esum x κ N - cZ (Zc x κ)| ≤
      C * (Real.log x / Zc x κ) * cZ (Zc x κ) + C * Real.log x ^ (2 : ℝ) * Real.exp (-(Real.log x ^ κ) / 50)

/-- The form with a saving of any power of `L`, which is what lines 590-593 and 618-635 use. -/
def RoughABody : Prop :=
  ∀ κ cA A : ℝ, 0 < κ → κ < 1 → 0 < cA → 0 < A → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
      |Dsum x κ N| ≤ C * Real.log x ^ (-A) ∧
      |Esum x κ N - cZ (Zc x κ)| ≤ C * (Real.log x / Zc x κ) * cZ (Zc x κ) + C * Real.log x ^ (-A)

/-- Lemma lem:rough from the classical prime number theorem for `μ`. -/
def Main : Prop := MuVP → RoughBody

/-- The weak form from the input the chain already has. -/
def MainA : Prop := ArcsMS.MuPNT → RoughABody

end Rough


-- CofDefs

/-!
# Frozen definitions for Cofactor (the paper, the first half of (eq:cofactorg): lines 239-243, 571-596)

Imports by name the frozen `EngAsmDefs` (Theorem thm:engine, `EngineAsm.EngineBody`, and `EngineAsm.VIn`),
`TypeIDefs` (the bilinear form `TypeI.Fb`, `TypeI.ApBody`, `TypeI.TypeIBody`) and `RoughDefs`
(`Rough.RoughABody`). Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `MobType x κ g g0` : `g` is of Möbius type (line 239): `g, g0 : ℕ → 𝔻` and `g(n) = g0(s(n)) μ(r(n))` whenever
 the `Z`-rough part `r(n)` is squarefree, `s(n)` being the `Z`-smooth part (`ArcsAL.sPart`, `ArcsAL.rPart`).
* `ShiuTau3` : a NAMED INPUT. Shiu's theorem [Shiu, Theorem 1] in the form of [Matomäki–Shao–Tao–Teräväinen,
 Forum Math. Pi 11 (2023), Lemma 2.17], for the one function `f = τ^3` (`f(p^ℓ) = (ℓ+1)^3 ≤ 8^ℓ`,
 `f(n) ≪_c n^c`), with `ε = 1/2`: for `X ≥ H ≥ X^{1/2}`, `1 ≤ q ≤ H^{1/2}` and `a` coprime to `q`,
 `∑_{X < n ≤ X+H, n ≡ a (q)} τ(n)^3 ≪ H/(φ(q) log X) · exp(∑_{p ≤ 2X, p ∤ q} 8/p)`.
* `CofBody` : the first bound of (eq:cofactorg), for every `A > 0` and every fixed `𝔞 ≥ 1`: there are `K_0` and
 `C_♭0`, not depending on `ν`, such that for all bands as in Theorem thm:engine (any start with
 `C_♭ log L ≤ w_i`, `C_♭ ≥ C_♭0`), every `ξ` multiplicative on `A_T` (given on primes; `ξ(a) = sig ξ a`), every
 `γ` and every `g` of Möbius type, `∑_{x < n ≤ 2x} g(n) 𝔉(𝔞n + ν) ≪ x L^{-A}`, the constant and the threshold
 depending on `𝔞, ν` and the fixed parameters only. ORDER: `𝔞` is fixed BEFORE `K_0` and `C_♭0`. Line 239 says
 that `K_0`, `C_♭` do not depend on `𝔞`; that is not claimed here, because the frozen statement of Theorem
 thm:engine fixes the constant of `MN' ≍ x` (its `cX`) before `K_0`, and here `mk = 𝔞n` has `MN' ≍ 𝔞x`. The
 deductions of sec:amp use a fixed `𝔞` (`𝔞 = a_2'`, or `𝔞 = 1` in Theorem thm:cofactor).
* `Main` : the target, `CofBody` from Theorem thm:engine, the Type I lemma, (eq:ap), the weak form of lem:rough,
 (U1) and Shiu's bound. The top-level audit discharges all but `ShiuTau3` with audited proofs.
-/

namespace Cof

open Dirty EngineEnd ArcsAL Finset

/-- `g` of Möbius type with smooth-part function `g0` (line 239), both with values in the unit disc. -/
def MobType (x κ : ℝ) (g g0 : ℕ → ℂ) : Prop :=
  (∀ n, ‖g n‖ ≤ 1) ∧ (∀ n, ‖g0 n‖ ≤ 1) ∧
    ∀ n : ℕ, 1 ≤ n → Squarefree (rPart (Real.exp (Real.log x ^ (1 - κ))) n) →
      g n = g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) n) *
        ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) n) : ℤ) : ℂ)

/-- Shiu's bound for `τ^3` ([Shiu, Theorem 1] as in [MSTT I, Lemma 2.17], `A = 8`, `ε = 1/2`). -/
def ShiuTau3 : Prop :=
  ∃ C X0 : ℝ, ∀ X H : ℝ, X0 ≤ X → X ^ (1 / 2 : ℝ) ≤ H → H ≤ X →
    ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ H ^ (1 / 2 : ℝ) → IsCoprime a (q : ℤ) →
      ∑ n ∈ (Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
          ((n.divisors.card : ℝ)) ^ 3 ≤
        C * (H / ((q.totient : ℝ) * Real.log X)) *
          Real.exp (∑ p ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p)

/-- The first bound of (eq:cofactorg) (lines 240-243). -/
def CofBody : Prop :=
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ γ g g0 : ℕ → ℂ),
            (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
            (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
            (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
            (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → MobType x κ g g0 →
            ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                g n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
              C * x * Real.log x ^ (-A)

/-- The target. -/
def Main : Prop :=
  EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn → ShiuTau3 →
    CofBody

end Cof


-- Cof2Defs

/-!
# Frozen definitions for Cofactor2 (the paper, the second half of (eq:cofactorg): lines 239-243, 598-636)

Imports by name the frozen `CofDefs`, and through it `EngAsmDefs` (Theorem thm:engine), `TypeIDefs` (`TypeI.Fb`,
`TypeI.TypeIBody`, `TypeI.ApBody`), `RoughDefs` (`Rough.cZ`, `Rough.RoughABody`) and `MsDefs` (`ArcsMS.RZ`).
Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `Lw w n` : the model `Λ_w(n) = ∏_{q ≤ w} q/(q-1) · 1_{q ∤ n}` (line 61), written `Rough.cZ w * ArcsMS.RZ w n`:
 `cZ w = ∏_{q ≤ w} q/(q-1)` and `RZ w n = 1` when every prime factor of `n` exceeds `w`, else `0`.
* `Cof2Body` : the second bound of (eq:cofactorg). For every `A > 0` there is `B`, depending on `A` ONLY (line 636:
 "at `A = 1` all exponents here are absolute"), such that for all `c, κ, θ` as in Theorem thm:engine and every
 fixed `𝔞 ≥ 1` there are `K_0` and `C_♭0` such that for all bands as there, all `ξ, γ` with values in the unit
 disc and all `w` with `L^B ≤ w ≤ Z`,
 `∑_{x < n ≤ 2x} (Λ(n) − Λ_w(n)) 𝔉(𝔞n + ν) ≪ x L^{-A}`, the constant and the threshold depending on `𝔞, ν` and
 the fixed parameters only. As in `Cof.CofBody`, `𝔞` is fixed before `K_0` and `C_♭0`.
* `Main` : the target, from Theorem thm:engine, the Type I lemma, (eq:ap), the weak form of lem:rough, (U1) and
 Shiu's bound (the same hypotheses as `Cof.Main`).
-/

namespace Cof2

open Dirty EngineEnd Finset

/-- The model `Λ_w` (line 61). -/
noncomputable def Lw (w : ℝ) (n : ℕ) : ℝ := Rough.cZ w * ArcsMS.RZ w n

/-- The second bound of (eq:cofactorg) (lines 240-243). -/
def Cof2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
        ∀ ν : ℤ, ν ≠ 0 →
          ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                  (((ArithmeticFunction.vonMangoldt n - Lw w n : ℝ)) : ℂ) *
                    TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
                C * x * Real.log x ^ (-A)

/-- The target. -/
def Main : Prop :=
  EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn → Cof.ShiuTau3 →
    Cof2Body

end Cof2


-- ThmCofDefs

/-!
# Frozen definitions for ThmCof (the paper, Theorems thm:cofactor, lines 178-187, and thm:low, lines
1160-1168; deduction at lines 243 and 1167)

Imports by name the frozen `Cof2Defs`, and through it `CofDefs` (`Cof.CofBody`, `Cof.MobType`), `TypeIDefs`
(`TypeI.av`), `RoughDefs`, `EngAsmDefs`. Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `Sh X ξ G ν x h` : the inner sum `S_h = ∑_{a ∈ A_T, x < ah - ν ≤ 2x} ξ(a) G(ah - ν)` of the theorem, over the
 tuples `a` of `X` (one prime from each band), `ξ` a function on the products.
* `Body1`, `Body2` : the two displays of Theorem thm:cofactor, `∑_h |S_h| ≪ x L^{-A}` with `G = g` of Möbius type
 and with `G = Λ - Λ_w`, for bands in the generality of the frozen `Cof.CofBody` and `Cof2.Cof2Body` (band
 `i` = the primes of `(e^{w_i}, e^{c w_i}]`, `8c w_i ≤ w_{i+1}`, `C_♭ log L ≤ w_i`, `c w_i ≤ L^ϑ`). The sum over
 `h` is over `1 ≤ h ≤ ⌊2x⌋ + |ν|`; `S_h = 0` for larger `h` (a pin).
* `StartBands X c θ x w1` : the bands of a `K`-subset `T` of the bands with start `w1` (lines 210-216):
 `w_i = w1 (8c)^{t_i}` with `t` strictly increasing (`t_i + 1` is the index of the band), `c w_i ≤ L^ϑ`.
* `Low1Body`, `Low2Body` : Theorem thm:low (lines 1162-1164): the two estimates for every start `w1` with
 `C_♭ log L ≤ w1 ≤ L^κ`, uniformly in `w1`, for every `C_♭ ≥ C_♭0`; `g` multiplicative with values in the unit
 disc and `g(p) = -1` for primes `p > Z` (`MultD` is the text of `Mob.MultD`).
* `Std1Body`, `Std2Body` : Theorem thm:cofactor as printed (lines 180-187): the standard start `w1 = L^κ`.
* `Main1 := Cof.CofBody → Body1`, `Main2 := Cof2.Cof2Body → Body2`, `MainLow := Body1 → Body2 → Low1Body ∧ Low2Body`,
 `MainStd := Low1Body → Low2Body → Std1Body ∧ Std2Body`.

NOT claimed: the printed theorems have ONE `K_0` (and one `C_♭`) for both displays. Here each display has its own,
because the frozen `Cof.CofBody` and `Cof2.Cof2Body` each assert the existence of one.
-/

namespace ThmCof

open Dirty EngineEnd Finset

open Classical in
/-- `S_h = ∑_{a ∈ A_T, x < ah - ν ≤ 2x} ξ(a) G(ah - ν)`. -/
noncomputable def Sh (X : Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) : ℂ :=
  ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
    if x < ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      ξ (TypeI.av a) * G ((((TypeI.av a * h : ℕ) : ℤ) - ν).toNat)
    else 0

/-- The first display of Theorem thm:cofactor, in the generality of `Cof.CofBody`. -/
def Body1 : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ g g0 : ℕ → ℂ),
            (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
            (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
            (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
            (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Cof.MobType x κ g g0 →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- The second display of Theorem thm:cofactor, in the generality of `Cof2.Cof2Body`. -/
def Body2 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
        ∀ ν : ℤ, ν ≠ 0 →
          ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                  ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
                C * x * Real.log x ^ (-A)

/-- The bands of a `K`-subset of the bands with start `w1` (lines 210-216): `w_i = w1 (8c)^{t_i}` with `t` strictly
increasing, and `c w_i ≤ L^ϑ`. The standard start is `w1 = L^κ`. -/
def StartBands (X : Data) (c θ x w1 : ℝ) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∃ t : Fin X.K → ℕ, StrictMono t ∧ ∀ i : Fin X.K, X.w i = w1 * (8 * c) ^ (t i)) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- Multiplicative with values in the unit disc (the text of `Mob.MultD`). -/
def MultD (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, ‖f n‖ ≤ 1

/-- Theorem thm:low, first estimate (lines 1162-1164): every start `C_♭ log L ≤ w1 ≤ L^κ`, every `C_♭ ≥ C_♭0`. -/
def Low1Body : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (w1 : ℝ) (X : Data) (_ : X.K = K0) (ξ g : ℕ → ℂ),
          Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
          StartBands X c θ x w1 → (∀ p : ℕ, ‖ξ p‖ ≤ 1) → MultD g →
          (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
          ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- Theorem thm:low, second estimate. `B` depends on `A` only. -/
def Low2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w1 : ℝ) (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
            Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
            StartBands X c θ x w1 → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-- Theorem thm:cofactor as printed, first display (lines 181-183): the standard start `w1 = L^κ`. -/
def Std1Body : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ g : ℕ → ℂ),
          StartBands X c θ x (Real.log x ^ κ) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) → MultD g →
          (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
          ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- Theorem thm:cofactor as printed, second display (lines 181, 184). `B` depends on `A` only. -/
def Std2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
            StartBands X c θ x (Real.log x ^ κ) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-- The first display from the first bound of (eq:cofactorg). -/
def Main1 : Prop := Cof.CofBody → Body1

/-- The second display from the second bound of (eq:cofactorg). -/
def Main2 : Prop := Cof2.Cof2Body → Body2

/-- Theorem thm:low (every start), each estimate with its own `K_0`. -/
def MainLow : Prop := Body1 → Body2 → Low1Body ∧ Low2Body

/-- Theorem thm:cofactor as printed (the standard start), each display with its own `K_0`. -/
def MainStd : Prop := Low1Body → Low2Body → Std1Body ∧ Std2Body

end ThmCof
