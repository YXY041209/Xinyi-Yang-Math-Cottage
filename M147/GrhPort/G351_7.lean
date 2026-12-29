module

public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import GrhPort.G213_6
public import GrhPort.G339_9
public import Lib.Weil.DualPair.WeilAction
public import Lib.Adelic.AutomorphicForms.Cuspidality
public import Lib.DiscreteSeries.Theta.BlockRule
public import Lib.DiscreteSeries.Theta.LocalCorrespondence
public import GrhPort.G246_9
public import GrhPort.G288_8
public import GrhPort.G222_8
public import Lib.Adelic.Witt.IwasawaDecomposition
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.MixedModel.ZeroTerm

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.General.Algebra.LevelModulus
section GrhPort0

/-!
# Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `New.modDatum` of indicator functions of classes. Finally it proves a lemma
of algebra: if ∏ (T - a i) = 0 with all a i ≠ 0 and ∏ (S T^k - α i a i^k) = 0 for every k > 0, then
∏ (S - α i) = 0.

## Main definitions and results

* `New.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `New.isSchwartzBruhat_residueDatum`: the function `New.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`New.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `New.Rows.liftFn_eq_residueDatum`, `New.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `New.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `New.exists_rho_finVec_vacElem_eq_sum_modDatum`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `New.modDatum` of the indicator
  functions of classes modulo `𝔪`, with values of `New.stdLattice.selfDualAddChar` as coefficients.
* `New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow`: the lemma of algebra just stated, for S and T in a
  ring that commute with the image of a ring homomorphism from a field K.

Notions from other files:
* `New.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`New.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open Matrix NumberField Ideal IsPrime Set Finset Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

/-- The product of finitely many places `u i` of `E` is contained in the prime of a place `w` if and
only if `w` is one of the `u i`. -/
lemma Rows.prod_places_le_iff {w : FinPlace E} :
    ∏ i : ι, (u i).asIdeal ≤ w.asIdeal ↔ ∃ i : ι, u i = w := by
  simp [prod_le, IsMaximal.eq_iff_le, ne_top, (u _).ext_iff]

variable [IsCMField E] (S : LevelPlaces E)

/-- The modulus M^c·Q if b is true and M^c otherwise, with M and Q the products of the places
`New.LevelPlaces.chosenPlace` and `New.LevelPlaces.twistPlace` of S. -/
noncomputable def LevelPlaces.levelModulus (c : ℕ) (b := true) : Modulus E where
  ideal :=
    (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
      if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1
  ne_bot := by simp [← absNorm_eq_zero_iff, prod_eq_zero_iff, ite_eq_iff]
  not_le_star := by
    -- A place that divides the modulus is a chosen place or a twist place, and none of these is
    -- conjugate to itself or to another.
    obtain ⟨-, h_conj⟩ := S.apart
    have h_place : ∀ w : FinPlace E,
        (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
          (if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1) ≤ w.asIdeal →
          ∃ i : S.ChosenIndex ⊕ S.TwistIndex, (S.chosenPlace ⊕ᵥ S.twistPlace) i = w := fun w hw ↦ by
      rw [Sum.exists]
      exact (w.isPrime.mul_le.1 hw).imp (fun h ↦ prod_places_le_iff.1 (w.isPrime.le_of_pow_le h))
        fun h ↦ prod_places_le_iff.1 (by cases b <;> simp_all [w.isPrime.ne_top])
    intro w hw hw'
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (h_place w hw) (h_place (star w) hw')
    exact h_conj i j (by rw [hi, hj])

/-- The modulus M·Q is the product of the chosen places and the twist places of S. -/
lemma LevelPlaces.ideal_levelModulus_one :
    (S.levelModulus 1).ideal =
      ∏ i : S.ChosenIndex ⊕ S.TwistIndex, ((S.chosenPlace ⊕ᵥ S.twistPlace) i).asIdeal := by
  simp [LevelPlaces.levelModulus]

/-- The modulus M is the product of the chosen places of S. -/
lemma LevelPlaces.ideal_levelModulus_one_false :
    (S.levelModulus 1 false).ideal = ∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal := by
  simp [LevelPlaces.levelModulus]

variable {S}

/-- Let `S` be a choice of chosen places and twist places of `E`, with products `M` and `Q`. For
`c ≠ 0` (the instance `NeZero c`), the places that divide the modulus `S.levelModulus c = M ^ c Q`
are the chosen places and the twist places. -/
lemma Rows.places_levelModulus {c : ℕ} [NeZero c] :
    (S.levelModulus c).places = Set.range (S.chosenPlace ⊕ᵥ S.twistPlace) := by
  ext w
  -- A prime contains `M ^ c Q` iff it contains `M` or `Q`, iff it is one of their factors.
  change (∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal) ^ c *
    ∏ i : S.TwistIndex, (S.twistPlace i).asIdeal ≤ w.asIdeal ↔ _
  rw [w.isPrime.mul_le, pow_le_iff (NeZero.ne c), prod_places_le_iff, prod_places_le_iff]
  simp

/-- For c ≠ 0 and a place dividing M or Q, the reduction from the residue ring modulo M^c·Q to the
residue field at that place. -/
noncomputable abbrev Rows.levelResidueAt {c : ℕ} [NeZero c] (i : S.ChosenIndex ⊕ S.TwistIndex) :
    (S.levelModulus c).ResidueRing →+* ResField ((S.chosenPlace ⊕ᵥ S.twistPlace) i) :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)

/-- If the ideal of 𝔪 is the product of the primes u i, then every u i divides 𝔪. -/
lemma Modulus.mem_places_of_ideal_eq_prod {𝔪 : Modulus E}
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) (i : ι) : u i ∈ 𝔪.places :=
  h𝔪.trans_le (prod_places_le_iff.2 ⟨i, rfl⟩)

/-- The injectivity in the Chinese remainder theorem: if the ideal of 𝔪 is the product of the
distinct primes u i, two matrices over O_E/𝔪 are equal if and only if their reductions at every
u i are equal. -/
lemma Modulus.matrix_eq_iff_map_modulusResidue_eq {𝔪 : Modulus E} (hu : u.Injective)
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) {a b : Type*} {x y : Matrix a b 𝔪.ResidueRing} :
    x = y ↔
      ∀ i : ι,
        x.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) =
          y.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) := by
  -- Reduce to one pair of entries, with representatives `c`, `d` in the ring of integers.
  simp only [← ext_iff, Matrix.map_apply, forall_comm (α := ι)]
  refine forall₂_congr fun i j ↦ ?_
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ :=
    And.intro (Ideal.Quotient.mk_surjective (x i j)) (Ideal.Quotient.mk_surjective (y i j))
  have h_red (k : ι) (hk : u k ∈ 𝔪.places) (e : 𝓞 E) :
      modulusResidue 𝔪 hk (Ideal.Quotient.mk 𝔪.ideal e) = algebraMap (𝓞 E) (ResField (u k)) e :=
    rfl
  -- `c - d` lies in the product of the distinct primes `u k` iff it lies in each of them.
  simp_rw [← hc, ← hd, h_red, Ideal.Quotient.eq, h𝔪, mem_prod_finPlace_iff hu,
    ← algebraMap_ResField_eq_zero, map_sub, sub_eq_zero]

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

section ResidueDataApi

open Matrix Set Valued Rows Modulus NumberField

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E}

/-- For a place `w` dividing the modulus `𝔪` and an element `k` of the integral finite adelic
unitary group `stdLevel E n`, reducing `k` modulo `𝔪` (`reductionGL`) and then modulo `w`
(`modulusResidue`) is the reduction `stdLevel.reduceAt w k` of `k` at `w`. -/
@[simp]
lemma Rows.reductionGL_map_modulusResidue (𝔪 : Modulus E) {w : FinPlace E} (h : w ∈ 𝔪.places)
    (k : stdLevel E n) :
    (reductionGL 𝔪 k).val.map (modulusResidue 𝔪 h) = (stdLevel.reduceAt w k).val := by
  ext i j
  exact modulusResidue_reduction 𝔪 h _

omit [DecidableEq n] [DecidableEq n'] in
/-- If the places of `𝔪` are the `w i`, then `New.residueDatum w f` (`f` of the reductions at the
`w i` on matrices integral there, `0` elsewhere) is the lift `New.Modulus.liftFn` to adelic vectors
of the function that sends a matrix `T` modulo `𝔪` to `f` of the reductions `modulusResidue` of `T`
at the `w i`; `vecToMatrix` reads a vector indexed by `n' × n` as a matrix. -/
lemma Rows.liftFn_eq_residueDatum {𝔪 : Modulus E} (h_places : places 𝔪 = range w)
    (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) :
    𝔪.liftFn
        ((fun T : Matrix n' n 𝔪.ResidueRing ↦
            f fun i : ι ↦ T.map (modulusResidue 𝔪 (h_places.ge ⟨i, rfl⟩))) ∘
          vecToMatrix (m := n) (m' := n')) =
      residueDatum w f := by
  classical
  ext x
  -- Both sides test whether the entries of `x` are integral at the places `w i`.
  have h_int : (∀ p : n' × n, idem 𝔪.places * x p ∈ Ô E) ↔
      ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) := by
    simp only [idem_mul_mem_Ô, h_places, forall_mem_range]
    exact forall_comm
  -- Reducing modulo `𝔪` and then modulo `w i` gives the residue of the component at `w i`.
  have h_res (i : ι) (hi : w i ∈ 𝔪.places) (z : 𝔸f E) (hz : idem 𝔪.places * z ∈ Ô E) :
      modulusResidue 𝔪 hi (𝔪.reduction ⟨idem 𝔪.places * z, hz⟩) = residueOrZero (z (w i)) := by
    simp [reduceAt, ← residueOrZero_coe, RingHom.codRestrict, hi]
  simp only [liftFn_apply, residueDatum, h_int]
  split_ifs <;> simp [h_res, map, vecToMatrix]

open Space stdLattice Ideal

/-- If no `w i` is conjugate to a `w j`, there is a modulus whose places are the `w i` and which
contains the intersection of these primes. -/
lemma exists_modulus_places_eq (hw : ∀ i j : ι, star (w i) ≠ w j) :
    ∃ 𝔪 : Modulus E,
      places 𝔪 = range w ∧ (Finset.univ.inf fun i : ι ↦ (w i).asIdeal) ≤ 𝔪.ideal := by
  -- Take the intersection of the `w i`; a prime contains it exactly if it is one of them.
  let I : Ideal (𝓞 E) := Finset.univ.inf fun i : ι ↦ (w i).asIdeal
  have h_le (u : FinPlace E) : I ≤ u.asIdeal ↔ ∃ i : ι, w i = u := by
    rw [u.isPrime.inf_le', ← prod_places_le_iff, u.isPrime.prod_le]
  have h_ne : I ≠ ⊥ := fun h_bot ↦
    let ⟨i, _, hi⟩ := Ideal.isPrime_bot.inf_le'.1 h_bot.le; (w i).ne_bot (le_bot_iff.1 hi)
  -- By `hw`, a prime and its conjugate do not both contain `I`.
  refine ⟨⟨I, h_ne, fun u hu hu' ↦ ?_⟩, Set.ext h_le, le_rfl⟩
  obtain ⟨i, rfl⟩ := (h_le u).1 hu
  obtain ⟨j, hj⟩ := (h_le _).1 hu'
  exact hw i j hj.symm

end

open Space stdLattice Ideal

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E} [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : Space E n s) (V' : Space E n' s')

omit [WeilData E] in
/-- If no `w i` is conjugate to a `w j`, then `New.residueDatum w f` (`f` of the reductions at the
`w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat at the places `w i`: it depends
only on the components there and, as a function of these, is locally constant of compact support. -/
lemma isSchwartzBruhat_residueDatum (hw : ∀ i j : ι, star (w i) ≠ w j) :
    IsSchwartzBruhat (range w) (residueDatum w f) := by
  obtain ⟨𝔪, h𝔪, -⟩ := exists_modulus_places_eq hw
  rw [← h𝔪, ← liftFn_eq_residueDatum h𝔪 f]
  exact isSchwartzBruhat_liftFn 𝔪 _

/-- The datum `New.modDatum` of a function `Ψ` on matrices modulo `𝔪` with the Gaussian
`Fock.vacVector` as real part is what the operator `schrodingerOp` of the lift of `Ψ` (`vecToMatrix`
reads vectors as matrices) makes of the vacuum `vacElem` of `V.hom V' = Hom(V, V')`. Here
`V : Space E n s` and `V' : Space E n' s'` have signs `s`, `s'` (units ±1), and `E` carries a CM
type (`CMType E`) and Weil data (`WeilData E`). For a function `Φ` on finite adelic vectors,
`New.Space.schrodingerOp W P Φ` is the operator on `𝒮 W` (the space on which `W.ϱ` acts, which
contains the vacuum `vacElem`) that realizes `Φ` at the places `P`: the combination of Heisenberg
translations whose counterpart in the Schrödinger model at `P` carries the indicator of the integral
vectors to `Φ`, if there is one. -/
@[simp↓]
lemma modDatum_vacVector (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    modDatum V V' 𝔪 Ψ Fock.vacVector =
      schrodingerOp (V.hom V') 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix))
        (Space.vacElem (V.hom V')) := by
  -- The operator of the real part commutes with `schrodingerOp` and, for the Gaussian, fixes the
  -- vacuum.
  simp [modDatum, integrated_schrodingerOp]

/-- Let the ideal of the modulus `𝔪` be `(star g)`, and let `x` be a finite adelic vector of
`V.hom V' = Hom(V, V')` with `g x` in `Ô E` (integral). Apply the Heisenberg operator `ϱ` of
`New.finVec x` (finite part `α x`, where `α` is the finite idele of the Weil data; real part zero)
to the vacuum `vacElem`. The result is `∑_T New.stdLattice.selfDualAddChar E (z T) • New.modDatum V
V' 𝔪 (Pi.single T 1) Fock.vacVector` for some `z`, where `T` runs over the matrices modulo `𝔪`, and
each datum has real part the Gaussian `Fock.vacVector`, equals the lift of the indicator of `T` at
the places dividing `𝔪`, and equals the vacuum elsewhere. -/
lemma exists_rho_finVec_vacElem_eq_sum_modDatum {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E) :
    ∃ z : Matrix n' n 𝔪.ResidueRing → 𝔸f E,
      (V.hom V').ϱ (finVec x) (Space.vacElem (V.hom V')) =
        ∑ T : Matrix n' n 𝔪.ResidueRing,
          selfDualAddChar E (z T) • modDatum V V' 𝔪 (Pi.single T 1) Fock.vacVector := by
  -- `x` differs by a lattice vector `y` from its part above the conjugates of the places of `𝔪`.
  -- The operator `finHeisenbergOp y` fixes the vacuum, and the translate of the vacuum by that part
  -- is the datum of an additive character modulo `𝔪` (`schrodingerOp_char_eq_translate_projOn`).
  -- First: for `a = c * conj g`, `c` integral, `a * conj (x q) = c * conj (g * x q)` is integral.
  have h_ker_mul (q : n' × n) (a : Ô E) (ha : 𝔪.reduction a = 0) : ↑a * star (x q) ∈ Ô E := by
    obtain ⟨c, rfl⟩ : ∃ c : Ô E, c * algebraMap (𝓞 E) (Ô E) (star g) = a := by
      simpa [𝔪.reduction_eq_zero_iff, h_ideal, map_span, mem_span_singleton'] using ha
    simpa [mul_assoc] using mul_mem c.2 (star_mem_Ô (hx q))
  let y : n' × n → 𝔸f E := star (idem 𝔪.places) • x - x
  have hy : y ∈ stdLattice E (n' × n) := fun q ↦ by
    have h_red : 𝔪.reduction (⟨idem 𝔪.places, idem_mem_Ô _⟩ - 1) = 0 := by
      simpa [sub_eq_zero] using 𝔪.reduction_idem_mul 1
    simpa [y, sub_mul] using star_mem_Ô (h_ker_mul q _ h_red)
  -- The character is `r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)` for the integral vector
  -- `u = 𝔪.generator * conj x`.
  let u : n' × n → Ô E := fun q ↦ ⟨𝔪.generator * star (x q),
    h_ker_mul q ⟨𝔪.generator, 𝔪.generator_spec.1⟩ (by simp [generator_spec])⟩
  have h_part : x + y = star (idem 𝔪.places • 𝔪.generator⁻¹.val • Subtype.val ∘ u) := by
    ext; simp [y, u]
  -- The translate is a multiple of the operator of that character applied to the vacuum.
  let W := V.hom V'
  have h_translate : W.ϱ (finVec x) W.vacElem =
      semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) •
        schrodingerOp W 𝔪.places (𝔪.liftFn fun r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u))
          W.vacElem := calc
    _ = semichar y • W.ϱ (finVec x) (W.ϱ (finVec y) W.vacElem) := by
      conv_lhs => rw [← finHeisenbergOp_vacElem hy]
      simp [W, finHeisenbergOp]
    _ = semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) • W.ϱ (finVec (x + y)) W.vacElem := by
      rw [rho_finVec_rho_finVec]
    _ = _ := by rw [schrodingerOp_char_eq_translate_projOn, projOn_vacElem, h_part]
  have h_lift : (fun r : n' × n → 𝔪.ResidueRing ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)) =
    (fun T ↦ 𝔪.primAddChar (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)) ∘ vecToMatrix := rfl
  rw [h_translate, h_lift, ← modDatum_vacVector, modDatum_eq_sum]
  -- The scalars `semichar y`, `selfDualAddChar E (half * star y ⬝ᵥ x)` and the values of
  -- `𝔪.primAddChar` are all values of `selfDualAddChar`.
  have h_psi : ∀ r : 𝔪.ResidueRing, ∃ a : 𝔸f E, 𝔪.primAddChar r = selfDualAddChar E a :=
    𝔪.reduction_surjective.forall.2 fun b ↦ ⟨_, 𝔪.primAddChar_reduction b⟩
  choose a ha using h_psi
  simp only [ha, Finset.smul_sum, smul_smul, semichar, ← AddChar.map_add_eq_mul]
  -- So `z T` is the sum of the arguments of the three scalars at `T`.
  exact ⟨fun T ↦ traceOneAdele * half * star y ⬝ᵥ y +
    (half * star y ⬝ᵥ x + a (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)), rfl⟩

end ResidueDataApi

end New

/-!
## Relations for S T^k in positive degree give the relation for S
-/

section PositiveDegreeDescent

open Polynomial Finset Ideal Quotient PiTensorProduct

/-- Let `S`, `T` lie in a `K`-algebra `Z` and let `α i`, `a i` be scalars with `a i ≠ 0`. If
`∏ (T - a i) = 0`, and `∏ (S T ^ k - α i * a i ^ k) = 0` for all `k > 0`, then `∏ (S - α i) = 0`. -/
lemma New.GaloisRep.aeval_prod_eq_zero_of_mul_pow {K Z : Type*} {n : ℕ} [Field K] [Ring Z]
    [Algebra K Z] {α a : Fin n → K} (S T : Z) (hT : aeval T (∏ i : Fin n, (X - C (a i))) = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i : Fin n, (X - C (α i))) = 0 := by
  -- Work in the `n`-th tensor power of `R = K[X] / (q)`, one factor for each index `i`.
  set q : K[X] := ∏ i, (X - C (a i))
  let R : Type _ := K[X] ⧸ span {q}
  have : Module.Finite K R := (monic_prod_X_sub_C a univ).finite_quotient
  -- The class `ξ` of `X` is a unit of `R`, as it divides `q - q(0)` and `q(0) ≠ 0`.
  let ξ : R := Ideal.Quotient.mk (span {q}) X
  have hX : IsUnit ξ := by
    refine isUnit_of_dvd_unit (map_dvd _ q.X_dvd_sub_C) ?_
    have hq0 : q.coeff 0 ≠ 0 := by simp [q, ha, prod_eq_zero_iff, coeff_zero_prod]
    simpa using (hq0.isUnit.map C).map (Ideal.Quotient.mk (span {q}))
  -- So `y = X ⊗ ⋯ ⊗ X` is a unit of a finite algebra: `p(y) = 0` for some `p` with `p(0) ≠ 0`.
  let y : PiTensorProduct K fun _ : Fin n ↦ R := tprodMonoidHom K (Pi.constRingHom (Fin n) R ξ)
  have hy : IsUnit y := (hX.map (Pi.constRingHom (Fin n) R)).map (tprodMonoidHom K)
  obtain ⟨p, hp0, hp⟩ : ∃ p : K[X], p.coeff 0 ≠ 0 ∧ aeval y p = 0 :=
    (IsAlgebraic.of_finite K y).exists_nonzero_coeff_and_aeval_eq_zero hy.mem_nonZeroDivisors
  -- `ev i` sends `X` to `(T, a i)`; it is well defined on `R` as `q(T) = 0` and `q(a i) = 0`.
  have h_vanish (i : Fin n) (r : K[X]) (hr : r ∈ span {q}) : aeval (T, a i) r = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (mem_span_singleton.1 hr) <| by
      simp [aeval_prod_apply, hT, q, prod_eq_zero (mem_univ i)]
  let ev (i : Fin n) : R →ₐ[K] Z × K := liftₐ (span {q}) (aeval (T, a i)) (h_vanish i)
  have hev (i : Fin n) : ev i ξ = (T, a i) := aeval_X (T, a i)
  -- `L i` multiplies `ev i r` by `(S, -α i)` and adds the two components in `Z`.
  let L (i : Fin n) : R →ₗ[K] Z :=
    LinearMap.coprod LinearMap.id (Algebra.linearMap K Z) ∘ₗ
      LinearMap.mulLeft K (S, -α i) ∘ₗ (ev i).toLinearMap
  have hL (i : Fin n) (k : ℕ) : L i (ξ ^ k) = S * T ^ k - algebraMap K Z (α i * a i ^ k) := by
    simp [L, hev, sub_eq_add_neg]
  -- The product of the `L i` sends `y ^ k` to `∏ (S * T ^ k - α i * a i ^ k)`, which is zero for
  -- `k > 0`; in the image of `p(y) = 0` only `p(0) • ∏ (S - α i)` is left.
  have h_image (k : ℕ) : lift (MultilinearMap.mkPiAlgebraFin K n Z) (map L (y ^ k)) =
      aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) := by
    simp_rw [y, ← map_pow]
    simp [hL, ← List.prod_ofFn, map_list_prod, Function.comp_def]
  have h_smul : p.coeff 0 • aeval S (∏ i : Fin n, (X - C (α i))) = 0 := calc
    _ = lift (MultilinearMap.mkPiAlgebraFin K n Z) (map L (aeval y p)) := by
      rw [aeval_eq_sum_range (p := p) y, sum_range_succ']
      simp only [map_add, map_sum, map_smul, h_image, hST _ (Nat.succ_pos _)]
      simp
    _ = 0 := by simp [hp]
  simpa [hp0] using h_smul

/-- Let `g : K →+* A` be a ring map from a field `K`, let `S`, `T` in `A` commute with the image of
`g`, and let `α i`, `a i` in `K` with `a i ≠ 0`. If `∏ (T - g (a i)) = 0`, and
`∏ (S T ^ k - g (α i * a i ^ k)) = 0` for all `k > 0`, then `∏ (S - g (α i)) = 0`. -/
lemma New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow {K A : Type*} {n : ℕ} [Field K] [Ring A]
    {g : K →+* A} {α a : Fin n → K} {S T : A} (hS_comm : ∀ c : K, Commute (g c) S)
    (hT_comm : ∀ c : K, Commute (g c) T) (hT : (∏ i : Fin n, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), (∏ i : Fin n, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i : Fin n, (X - C (α i))).eval₂ g S = 0 := by
  -- The centralizer `Z` of the image of `g` contains `S` and `T`. It is a `K`-algebra, in which
  -- `eval₂ g` is `aeval`.
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have h_mem (x : K) : g x ∈ Z := by
    simp +contextual [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm]
  let : Algebra K Z := (g.codRestrict Z h_mem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.2 (g c) (Set.mem_range_self c))
  have h_eval (P : K[X]) (x : Z) : eval₂ g x P = 0 ↔ aeval x P = 0 := by
    have h_coe : (aeval x P : A) = eval₂ g x P := hom_eval₂ P _ Z.subtype x
    rw [← h_coe, ZeroMemClass.coe_eq_zero]
  exact (h_eval _ S').2 <| aeval_prod_eq_zero_of_mul_pow S' T' ((h_eval _ T').1 hT) ha
    fun k hk ↦ (h_eval _ (S' * T' ^ k)).1 (hST k hk)

end PositiveDegreeDescent

end GrhPort0

-- Lib.Weil.DualPair.MixedModel
section GrhPort1

/-!
# Mixed models and zero terms of a pair with one split space: Levi and radical laws

Let V = range l ⊕ ιV₀ ⊕ range k be a splitting of a hermitian space V over V₀
(`New.Space.Splitting`: isotropic dual frames k, l and an isometry ι, the field `i`, from V₀), and
let T be another space. The splitting induces splittings of Hom(V,T) and Hom(T,V). This file
computes, for these, the zero term and the mixed model of the representation `New.pairWeil` of the
pair.

* `New.Space.Splitting.homSource`, `New.Space.Splitting.homTarget`: the induced splittings of
  Hom(V,T) over Hom(V₀,T) and of Hom(T,V) over Hom(T,V₀).
* `New.Space.Splitting.homSlice`: the term f[x] of an adelic n' × p matrix x in the mixed model;
  `New.Space.Splitting.hasSum_theta_homSlice`: θ(f) is the sum of the θ(f[T.x⁻¹x]) over rational
  x; `New.Space.Splitting.symm_homSource_zeroTerm_eq_integral`: the integral of the terms over
  adelic x is the zero term for the splitting with k and l exchanged;
  `New.Space.Splitting.homSlice_rho`: the law of f[x] under the Heisenberg operators.
* `New.Space.Splitting.homSource_zeroTerm_pairWeil`,
  `New.Space.Splitting.homTarget_zeroTerm_pairWeil`: the zero term of ω(g,h)f, resp. ω(h,g)f, when
  gk = km.
* `New.Space.Splitting.homSlice_levi`, `New.Space.Splitting.homSlice_radicalElement`: the laws of
  f[x] under the Levi subgroup and under the radical of the stabiliser of range k.

Notions from other files:
* `New.pairWeil V T a b (g, h)`, written ω_{a,b}(g,h): the Weil representation of x ↦ h x g⁻¹ on the
  data of Hom(V,T), twisted by a(det h) b(det g)⁻¹.
* `New.Space.ϱ`: the Heisenberg operators on the data space 𝒮 of a space.
* `New.Space.Splitting.zeroTerm` (ev): the mean of f(ιy + kb) over b in 𝔸^p / E^p;
  `New.Space.Splitting.slice x f` is ev(ϱ(lx) f).

`kAdelic`, `iAdelic` and `lAdelic` are the frames in adelic coordinates; `kCoord`, `iCoord` and
`lCoord` send kb + ιw + la to b, w and a. In formulas ȷ is `WeilData.j`, ψ is `stdAddChar`, υ is the
splitting character and * is the conjugate transpose.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Space

open Matrix Kronecker WeilData G Fintype AutChar

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {n₀ p : Type} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s')
  (a b : AutChar E) {n₁ q : Type} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

/-- For a space T with adelic frame x, the invertible adelic matrix (x⁻¹)* ε, with inverse ε x*,
where ε is the standard form of its signs. -/
def dualFrame : GL n' (𝔸 E) where
  val := T.x⁻¹.1ᴴ * stdForm E s'
  inv := stdForm E s' * T.xᴴ
  val_inv := by simp [conjTranspose_nonsing_inv, Matrix.mul_assoc]
  inv_val := by simp [conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- For q = (g, h), the Heisenberg operator ϱ(x) of Hom(V,T) moves past ω_{a,b}(q) by turning x,
read as an n' × n matrix, into h⁻¹xg: ϱ(x) ω(q) f = ω(q) ϱ(h⁻¹xg) f. -/
lemma rho_pairWeil (q : G E s × G E s') (x : n' × n → 𝔸 E) (f : 𝒮 (V.hom T)) :
    ϱ (V.hom T) x (pairWeil V T a b q f) =
      pairWeil V T a b q (ϱ (V.hom T) (matrixToVec
        (q.snd⁻¹.adeleMatrix * vecToMatrix x * q.fst.adeleMatrix)) f) := by
  -- ↓: `adeleMatrix_onHom` must act before simp unfolds the matrix of `onHom` into `toUnitary`.
  simp [pairWeil, omega_rho, ↓adeleMatrix_onHom, adeleMatrix, Matrix.mul_assoc,
    kronecker_mulVec_eq_matrixToVec]

namespace Splitting

/-! ### The induced splittings and their frames -/

/-- From a splitting (k, l, ι) of V over V₀, the splitting of Hom(V,T) over Hom(V₀,T) with
frames J_T⁻¹⊗(k*J)ᵀ, 1⊗(l*J)ᵀ, 1⊗(J₀⁻¹ι*J)ᵀ; the first spans the maps killing k^⊥. -/
def homSource : (V.hom T).Splitting (V₀.hom T) (n' × p) where
  k := T.J⁻¹ ⊗ₖ (D.kᴴ * V.J)ᵀ
  l := 1 ⊗ₖ (D.lᴴ * V.J)ᵀ
  i := 1 ⊗ₖ (V₀.J⁻¹ * D.iᴴ * V.J)ᵀ
  gram_kk := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ll := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_lk := by
    rw [← conjTranspose_inj]
    simp [-gram_kl, conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ik := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_il := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  card_eq := by
    simp [D.card_eq]
    ring

/-- From a splitting (k, l, ι) of V over V₀, the splitting of Hom(T,V) over Hom(T,V₀) with
frames k⊗J_Tᵀ, l⊗1, ι⊗1. -/
def homTarget : (T.hom V).Splitting (T.hom V₀) (p × n') where
  k := D.k ⊗ₖ T.Jᵀ
  l := D.l ⊗ₖ 1
  i := D.i ⊗ₖ 1
  gram_kk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ll := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_lk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ik := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_il := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  card_eq := by
    simp [D.card_eq]
    ring

/-- The zero term on Hom(V,T) is the same for two splittings of V with orthogonal frames k and
equal ι. -/
lemma zeroTerm_homSource_congr {D' : V.Splitting V₀ q} (hk : D'.kᴴ * V.J * D.k = 0)
    (hi : D'.i = D.i) :
    (D'.homSource T).zeroTerm = (D.homSource T).zeroTerm := by
  apply zeroTerm_congr
  · simp [hk, hom, homSource, conjTranspose_kronecker, conjTranspose_J,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  · simp [hi, homSource]

/-- Zero terms on Hom(·, T) can be taken in stages: for splittings D of V over V₀ and D' of V₀ over
V₁, the zero term for the splitting of Hom(V,T) induced by the composite `D.comp D'` is the zero
term for D' applied after the zero term for D. -/
lemma zeroTerm_homSource_comp (D' : V₀.Splitting V₁ q) (f : 𝒮 (V.hom T)) :
    ((D.comp D').homSource T).zeroTerm f =
      (D'.homSource T).zeroTerm ((D.homSource T).zeroTerm f) := by
  -- By `zeroTerm_congr`, as `(D.comp D').k` is isotropic, the zero term is that of
  -- `(D.homSource T).comp (D'.homSource T)`, which `zeroTerm_comp` computes in stages.
  have h_iso := (D.comp D').gram_kk
  have h_zeroTerm_eq :
      ((D.comp D').homSource T).zeroTerm = ((D.homSource T).comp (D'.homSource T)).zeroTerm := by
    apply zeroTerm_congr
    · -- simp_all, not simp: the blocks of `h_iso` are needed to simplify the goal.
      simp_all [comp, hom, homSource, ← ext_iff, Matrix.mul_assoc, conjTranspose_kronecker,
        conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_J, ← mul_kronecker_mul,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul]
    · simp [comp, hom, homSource, Matrix.mul_assoc, ← mul_kronecker_mul, ← transpose_mul,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [h_zeroTerm_eq, zeroTerm_comp]

section

omit [WeilData E]

/-- The adelic k-frame of the splitting `New.Space.Splitting.homSource` of Hom(V,T) is the Kronecker
product of the inverse of `New.Space.dualFrame` of T with the transpose of `lCoord`. -/
lemma homSource_kAdelic : (D.homSource T).kAdelic = ↑T.dualFrame⁻¹ ⊗ₖ D.lCoordᵀ := by
  simp [kAdelic, hom, homSource, Matrix.mul_assoc, map_kronecker, map_J_inv, transpose_map, map_J,
    ← mul_kronecker_mul, ← transpose_mul, dualFrame, lCoord]

/-- The adelic l-frame of the splitting `New.Space.Splitting.homSource` of Hom(V,T) is the Kronecker
product of x_T⁻¹ with the transpose of `kCoord`, where x_T is the point of T. -/
lemma homSource_lAdelic : (D.homSource T).lAdelic = ↑T.x⁻¹ ⊗ₖ D.kCoordᵀ := by
  simp [lAdelic, hom, homSource, Matrix.mul_assoc, map_kronecker, transpose_map, map_J,
    ← mul_kronecker_mul, ← transpose_mul, kCoord]

lemma homSource_iAdelic : (D.homSource T).iAdelic = 1 ⊗ₖ D.iCoordᵀ := by
  simp [iAdelic, ratMap, hom, homSource, Matrix.mul_assoc, map_kronecker, transpose_map, map_J_inv,
    map_J, ← mul_kronecker_mul, ← transpose_mul, iCoord]

lemma homTarget_kAdelic : (D.homTarget T).kAdelic = D.kAdelic ⊗ₖ T.dualFrameᵀ := by
  simp [kAdelic, hom, homTarget, map_kronecker, transpose_map, map_J, ← mul_kronecker_mul,
    ← transpose_mul, dualFrame]

lemma homTarget_iAdelic : (D.homTarget T).iAdelic = D.iAdelic ⊗ₖ 1 := by
  simp [iAdelic, ratMap, hom, homTarget, map_kronecker, ← mul_kronecker_mul, ← transpose_mul]

end

/-! ### The mixed model on Hom(V,T) -/

/-- For an adelic n′×p matrix x, the map f ↦ f[x]: the zero term, along maps killing k^⊥, of
ϱ(x̃)f, where x̃ ∈ Hom(V,T) has x̃k = x and kills l, ι. -/
def homSlice (x : Matrix n' p (𝔸 E)) : 𝒮 (V.hom T) →L[ℂ] 𝒮 (V₀.hom T) :=
  (D.homSource T).zeroTerm ∘L ϱ (V.hom T) (matrixToVec (x * D.kCoord))

/-- For a splitting `D` of V over V₀ and an adelic n′ × p matrix x, `New.Space.Splitting.homSlice`
at x_T⁻¹x (x_T the point of T) equals `New.Space.Splitting.slice` at x, read as a vector on n′ × p,
for `homSource`. That is the splitting of Hom(V,T) over Hom(V₀,T) induced by `D`. A slice at x is
the bounded map f ↦ ev(ϱ(lx)f) from 𝒮(Hom(V,T)) to 𝒮(Hom(V₀,T)). -/
lemma homSlice_eq_slice (x : Matrix n' p (𝔸 E)) :
    D.homSlice T (T.x⁻¹.val * x) = (D.homSource T).slice (matrixToVec x) := by
  simp [homSlice, slice, homSource_lAdelic, kronecker_mulVec_eq_matrixToVec]

/-- For split V and any datum f on Hom(V,T), θ(f) is the convergent sum of the θ(f[x]) over
rational n' × p matrices x, taken at the adelic matrices x_T⁻¹x (x_T the point of T), f[x] being
the term of x in the mixed model. -/
lemma hasSum_theta_homSlice (f : 𝒮 (V.hom T)) :
    HasSum (fun x : Matrix n' p E ↦
      θ (V₀.hom T) (D.homSlice T (T.x⁻¹.val * Matrix.map x toAdele) f))
      (θ (V.hom T) f) := by
  simp_rw [homSlice_eq_slice]
  exact (Equiv.curry n' p E).hasSum_iff.mp ((D.homSource T).hasSum_theta_slice f)

/-- On Hom(V,T), the zero term for the splitting with k and l exchanged, that is along the maps
killing l^⊥, is the integral over adelic x, in rational coordinates, of the terms of the mixed model
(the terms f[x_T⁻¹x], by `New.Space.Splitting.homSlice_eq_slice`). -/
lemma symm_homSource_zeroTerm_eq_integral (f : 𝒮 (V.hom T)) :
    (D.symm.homSource T).zeroTerm f = ∫ x : n' × p → 𝔸 E, (D.homSource T).slice x f := by
  -- Replace the zero term by that of `H.symm`; it is a mean over the quotient by the rational
  -- vectors, which unfolds into the integral of the mixed model.
  set H : (V.hom T).Splitting (V₀.hom T) (n' × p) := D.homSource T
  -- Both splittings have the same `i`, and their frames `k` are orthogonal, as `l` is isotropic.
  have h_zeroTerm_symm : (D.symm.homSource T).zeroTerm = H.symm.zeroTerm := by
    apply H.symm.zeroTerm_congr
    · simp [symm, homSource, H, gram_ll, conjTranspose_kronecker, conjTranspose_J, hom_J,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
    · simp [symm, homSource, H]
  ext y
  -- At each `x`, the values of the terms `f[ξ + x]` at `y` sum over rational `ξ` to the value of
  -- `f` at `ι y + l x`: the expansion `hasSum_theta_slice` of θ at the translate of `f`.
  have h_sum (x : n' × p → 𝔸 E) :
      HasSum (fun ξ : New.ratVectors E (n' × p) ↦ H.slice (ξ +ᵥ x) f y)
        (f (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x)) := by
    refine (Equiv.ofInjective _ (toAdele (E := E)).injective.comp_left).hasSum_iff.mp ?_
    -- After reindexing, the index is a rational vector ξ, which acts by adding `toAdele ∘ ξ`.
    show HasSum (fun ξ : n' × p → E ↦ H.slice (toAdele ∘ ξ + x) f y) _
    simpa [mulVec_add] using
      H.hasSum_theta_slice ((V.hom T).ϱ (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x) f)
  -- Evaluation at `y` is the continuous linear map `evalAt`, so it commutes with the integral.
  let evalAt := (V₀.hom T).rawTheta ∘L (V₀.hom T).ϱ y
  have h_int := H.integrable_slice f
  -- Unfold the mean over the quotient by the rational vectors, which has volume one.
  have h_unfold :
      quotMean (New.ratVectors E (n' × p)) (fun x ↦ f (H.iAdelic *ᵥ y + H.lAdelic *ᵥ x)) =
        ∫ x, evalAt (H.slice x f) := by
    simpa [symm, kAdelic, lAdelic, iAdelic] using
      quotMean_tsum_eq_integral _ _ (evalAt.integrable_comp h_int)
        (H.symm.isContPeriodic_along_k f y) h_sum
  rw [h_zeroTerm_symm, zeroTerm_apply]
  exact h_unfold.trans (evalAt.integral_comp_comm h_int)

/-- For split V, y in Hom(V,T) and f[x] = `New.Space.Splitting.homSlice` x f:
(ϱ(y)f)[x] = ψ(½ȷ tr((yl)*ε'(2x + yk))) ϱ(yι) f[x + yk], with ε' the standard form of T. -/
lemma homSlice_rho (x : Matrix n' p (𝔸 E)) (y : Matrix n' n (𝔸 E)) (f : 𝒮 (V.hom T)) :
    D.homSlice T x (ϱ (V.hom T) (matrixToVec y) f) =
      (stdAddChar E
          (toAdele (j / 2) *
            ((y * D.lAdelic)ᴴ * stdForm E s' * (x + x + y * D.kAdelic)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (y * D.iAdelic)) (D.homSlice T (x + y * D.kAdelic) f) := by
  -- The law `isMixedLaw_slice` of the splitting `D.homSource T`, in matrix coordinates.
  simpa [adelicHeisenberg, add_assoc, kCoord, lCoord, iCoord, dualFrame, homSlice, slice,
    homSource_lAdelic, homSource_kAdelic, homSource_iAdelic, conjTranspose_kronecker, mulVec_add,
    kronecker_mulVec_eq_matrixToVec, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul] using
    (D.homSource T).isMixedLaw_slice (matrixToVec (T.x.val * x)) (matrixToVec y) f

/-- The character `New.WeilData.upsilonU1` is υ on the norm-one ideles. -/
private lemma upsilonU1_apply (u : unitary (𝔸 E)) : upsilonU1.val u = υ.1 (Unitary.toUnits u) :=
  rfl

/-- On a norm-one idele u, the character `New.chiAdelic` x ↦ υ(x)|x|^(−1/2) is υ: the idele norm
of u is one. -/
@[simp↓]
lemma chiAdelic_toUnits (u : unitary (𝔸 E)) : chiAdelic (Unitary.toUnits u) = upsilonU1.val u := by
  simp [ideleAbs_eq_one_of_mem_unitary, chiAdelic, upsilonU1_apply]

omit [WeilData E] in
/-- If g k = k m for an invertible adelic p × p matrix m (`hk`), and g₀ is the block of g on ιV₀,
that is, the ι-coordinates of gι (`hi`), then det g = (det m / star (det m)) · det g₀. -/
lemma det_eq_divStar_mul (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E)) (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) :
    g.det = divStar m.det * g₀.det := by
  -- In the frame `(k, ι, l)` the matrix of `g` is block triangular with diagonal blocks
  -- `m`, `g₀` and `m⁻¹ᴴ`.
  let P : Matrix n ((p ⊕ n₀) ⊕ p) (𝔸 E) := (D.kAdelic.fromCols D.iAdelic).fromCols D.lAdelic
  let Q : Matrix ((p ⊕ n₀) ⊕ p) n (𝔸 E) := (D.kCoord.fromRows D.iCoord).fromRows D.lCoord
  have hPQ : P * Q = 1 := by simpa [P, Q, fromCols_mul_fromRows] using D.sum_frame_mul_coord_eq_one
  -- ↓: the block products must be formed before simp rewrites the blocks themselves.
  have hQP : Q * P = 1 := by simp [P, Q, ↓fromRows_mul_fromCols]
  have h_det : (g.det : 𝔸 E) = (m.det : 𝔸 E) * g₀.det * star ((m.det⁻¹ : (𝔸 E)ˣ) : 𝔸 E) := by
    rw [coe_det, ← det_conj_of_mul_eq_one hQP hPQ, fromRows_mul]
    simp [P, D.lCoord_mul_adeleMatrix hk, ↓fromRows_mul_fromCols, hk, hi, Matrix.mul_assoc]
  -- Reorder: det m · star (det m)⁻¹ is divStar (det m).
  apply Subtype.ext
  rw [h_det, Submonoid.coe_mul, coe_divStar]
  ring

/-- Suppose g k = k m with m ∈ GL_p(𝔸) (`hk`), and g₀ is the block of g on ιV₀ (`hi`). On Hom(V,T),
ev ω_{aυ^p,b}(g,h)f = χ_T(det m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) ev f,
with ev the zero term, n′ the rank of T and χ_T(x) = b(x/x̄)υ(x)^(−n′) (`New.AutChar.spaceChar`). -/
lemma homSource_zeroTerm_pairWeil (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E))
    (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) (h : G E s')
    (f : 𝒮 (V.hom T)) :
    (D.homSource T).zeroTerm (pairWeil V T (a * upsilonU1 ^ card p) b (g, h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) ((D.homSource T).zeroTerm f) := by
  -- On the maps `x' * D.lCoord` the pair `(g, h)` acts by `x' ↦ h x' mᴴ` (in the coordinates
  -- `T.dualFrame`).
  let M : Matrix (n' × p) (n' × p) (𝔸 E) :=
    (T.dualFrame.val * h.adeleMatrix * T.dualFrame⁻¹.val) ⊗ₖ m.valᴴᵀ
  have h_lCoord_inv : D.lCoord * g⁻¹.adeleMatrix = m.valᴴ * D.lCoord := by
    have h_adj : (g.adeleMatrix * D.kAdelic)ᴴ = (D.kAdelic * m.val)ᴴ := congrArg conjTranspose hk
    simpa [lCoord, adeleMatrix_inv, Matrix.mul_assoc] using congrArg (· * stdForm E s) h_adj
  have h_onHom_kAdelic :
      (G.onHom (g, h)).adeleMatrix * (D.homSource T).kAdelic = (D.homSource T).kAdelic * M := by
    simp [M, h_lCoord_inv, homSource_kAdelic, ← mul_kronecker_mul,
      ← transpose_mul, Matrix.mul_assoc]
  have h_onHom_iAdelic :
      (D.homSource T).iCoord * ((G.onHom (g, h)).adeleMatrix * (D.homSource T).iAdelic) =
        (G.onHom (g₀, h)).adeleMatrix := by
    -- Without -coord_mul_frame_mul, simp loops between it and the bracketing by mul_assoc.
    simp [iCoord, ← hi, adeleMatrix_inv, -coord_mul_frame_mul, homSource_iAdelic, Matrix.mul_assoc,
      conjTranspose_kronecker, conjTranspose_transpose_eq_transpose_conjTranspose,
      ← mul_kronecker_mul, ← transpose_mul]
  have h_det_M : M.det = (Unitary.toUnits h.det ^ card p * star m.det ^ card n').val := by
    rw [det_kronecker, det_units_conj, det_transpose, det_conjTranspose]
    simp
  -- The factors `upsilonU1 (det h) ^ p` cancel, and `det g = (det m / star (det m)) * det g₀`.
  -- ↓: map_mul and map_pow split the character values before simp unfolds the characters.
  have h_char : pairChar (a * upsilonU1 ^ card p) b (g, h) *
        (chiAdelic (Unitary.toUnits h.det ^ card p * star m.det ^ card n'))⁻¹ =
      ((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n' *
        pairChar a b (g₀, h) := by
    simp [pairChar_apply, D.det_eq_divStar_mul g g₀ m hk hi, ↓map_mul, ↓map_pow, chiAdelic, υ_star,
      mul_pow, spaceChar, baseChange_apply_coe_toFun]
    field_simp
  rw [pairWeil_apply, map_smul, (D.homSource T).zeroTerm_omega (G.onHom (g₀, h)) h_onHom_iAdelic
    h_onHom_kAdelic _ h_det_M, pairWeil_apply, smul_smul, smul_smul, h_char]

/-- Suppose g k = k m with m ∈ GL_p(𝔸) (`hk`), and g₀ is the block of g on ιV₀ (`hi`). On Hom(T,V),
ev ω_{a,bυ^p}(h,g)f = χ(det m) |det m|^(n′/2) ω_{a,b}(h,g₀) ev f, with ev the zero term, n′ the rank
of T and χ(x) = a(x/x̄)υ(x)^(−n′) (`New.AutChar.spaceChar`). -/
lemma homTarget_zeroTerm_pairWeil (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E))
    (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) (h : G E s')
    (f : 𝒮 (T.hom V)) :
    (D.homTarget T).zeroTerm (pairWeil T V a (b * upsilonU1 ^ card p) (h, g) f) =
      (((a.spaceChar (card n')).val m.det).val * √(ideleAbs m.det) ^ card n') •
        pairWeil T V₀ a b (h, g₀) ((D.homTarget T).zeroTerm f) := by
  -- On the maps `k y` the pair `(h, g)` acts by `y ↦ m y h⁻¹` (in the coordinates `T.dualFrame`).
  let M : Matrix (p × n') (p × n') (𝔸 E) :=
    m.val ⊗ₖ (T.dualFrame.val * h⁻¹.adeleMatrix * T.dualFrame⁻¹.val)ᵀ
  have h_onHom_kAdelic :
      (G.onHom (h, g)).adeleMatrix * (D.homTarget T).kAdelic = (D.homTarget T).kAdelic * M := by
    simp [M, hk, homTarget_kAdelic, ← mul_kronecker_mul, ← transpose_mul]
  have h_onHom_iAdelic :
      (D.homTarget T).iCoord * ((G.onHom (h, g)).adeleMatrix * (D.homTarget T).iAdelic) =
        (G.onHom (h, g₀)).adeleMatrix := by
    simp [iCoord, ← hi, homTarget_iAdelic, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← transpose_mul]
  have h_det_M : M.det = (m.det ^ card n' * Unitary.toUnits h⁻¹.det ^ card p).val := by
    rw [det_kronecker, det_transpose, det_units_conj]
    -- The determinant of `h⁻¹` is that of its matrix, by definition.
    rfl
  -- The factors `upsilonU1 (det h) ^ p` cancel, and `det g = (det m / star (det m)) * det g₀`.
  -- ↓: map_mul and map_pow split the character values before simp unfolds the characters.
  have h_char : pairChar a (b * upsilonU1 ^ card p) (h, g) *
        (chiAdelic (m.det ^ card n' * Unitary.toUnits h⁻¹.det ^ card p))⁻¹ =
      ((a.spaceChar (card n')).val m.det).val * √(ideleAbs m.det) ^ card n' *
        pairChar a b (h, g₀) := by
    simp [pairChar_apply, D.det_eq_divStar_mul g g₀ m hk hi, ↓map_mul, ↓map_pow, chiAdelic, mul_pow,
      spaceChar, baseChange_apply_coe_toFun]
    field_simp
  rw [pairWeil_apply, map_smul, (D.homTarget T).zeroTerm_omega (G.onHom (h, g₀)) h_onHom_iAdelic
    h_onHom_kAdelic _ h_det_M, pairWeil_apply, smul_smul, smul_smul, h_char]

/-! ### The Levi and radical laws -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For the Levi element g = `New.Space.Splitting.levi` (m, g₀), which has gk = km and gι = ιg₀:
(ω_{aυ^p,b}(g,h)f)[x] = χ_T(det m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) f[h⁻¹xm],
with f[x] = `New.Space.Splitting.homSlice` x f, n′ the rank of T and χ_T(y) = b(y/ȳ)υ(y)^(−n′). -/
lemma homSlice_levi (m : GL p (𝔸 E)) (g₀ : G E s₀) (h : G E s') (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T (a * upsilonU1 ^ card p) b (D.levi (m, g₀), h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) (D.homSlice T (h⁻¹.adeleMatrix * x * m.val) f) := by
  -- Move the pair past `ϱ` by `rho_pairWeil`, then past the zero term.
  -- The hole is the matrix form of `D.levi (m, g₀)`, which simp reaches by unfolding `levi`.
  simp [D.homSource_zeroTerm_pairWeil T a b _ g₀ m, homSlice, levi, Matrix.mul_assoc,
    rho_pairWeil, Matrix.mul_add, Matrix.add_mul]

/-- For the unipotent element u = `New.Space.Splitting.radicalElement` c z, which fixes k:
(ω_{a,b}(u,1)f)[x] = ψ(½ tr(z x*ε′x)) ϱ(x c* ε₀) f[x], where ε′, ε₀ are the standard forms of T
and V₀ and f[x] = `New.Space.Splitting.homSlice` x f. -/
lemma homSlice_radicalElement (c : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)) (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T a b (D.radicalElement c z, 1) f) =
      (stdAddChar E (toAdele (2⁻¹ : E) * (z * (xᴴ * stdForm E s' * x)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (x * cᴴ * stdForm E s₀)) (D.homSlice T x f) := by
  -- The radical element does not change the zero term, so the left side is the term at `0` of
  -- `ϱ (matrixToVec y) f` for the `y` below; the law `homSlice_rho` computes it.
  obtain ⟨h_kAdelic, h_iAdelic⟩ : D.ActsOnFrame (D.radicalElement c z) (1 : GL p (𝔸 E)).val ∧
      D.iCoord * ((D.radicalElement c z).adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) 1 := by
    simpa using D.exists_eq_radicalElement_iff.1 ⟨c, z, rfl⟩
  have h_zeroTerm_radicalElt (u : 𝒮 (V.hom T)) :
      (D.homSource T).zeroTerm (pairWeil V T a b (D.radicalElement c z, 1) u) =
        (D.homSource T).zeroTerm u := by
    rw [← div_mul_cancel a (upsilonU1 ^ card p), homSource_zeroTerm_pairWeil D T
      (a / upsilonU1 ^ card p) b (D.radicalElement c z) 1 1 h_kAdelic h_iAdelic]
    simp [Prod.mk_one_one]
  let y : Matrix n' n (𝔸 E) := x * D.kCoord * (D.radicalElement c z).adeleMatrix
  have h_sourceTerm_eq :
      D.homSlice T x (pairWeil V T a b (D.radicalElement c z, 1) f) =
        D.homSlice T 0 ((V.hom T).ϱ (matrixToVec y) f) := by
    simp [y, homSlice, rho_pairWeil, h_zeroTerm_radicalElt]
  -- After the law `homSlice_rho` the two sides differ only in the value of `stdAddChar E`.
  -- The matrix of `radicalElement c z` turns its argument into a term in `c` and terms in `z`,
  -- `zᴴ`. By `stdAddChar_inv_two_mul_add_star` the value depends only on `t + star t`. The term in
  -- `c` is `j` times a self-conjugate adele and drops out of this sum; the terms in `z` and `zᴴ`
  -- are conjugate.
  set X : Matrix p p (𝔸 E) := xᴴ * (stdForm E s' * x) with hX
  have h_char : stdAddChar E (toAdele (j / 2) *
        ((y * D.lAdelic)ᴴ * stdForm E s' * (0 + 0 + y * D.kAdelic)).trace) =
      stdAddChar E (toAdele (2⁻¹ : E) * (z * X).trace) := by
    rw [← stdAddChar_inv_two_mul_add_star, eq_comm, ← stdAddChar_inv_two_mul_add_star]
    congr 1
    simp [y, radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, hX, ← trace_conjTranspose, trace_mul_comm cᴴ, (stdForm E _).trace_mul_comm,
      z.trace_mul_comm]
    grind
  rw [h_sourceTerm_eq, homSlice_rho, h_char]
  simp [y, radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, ← hX]

end Splitting

end New.Space

end

end GrhPort1

-- Lib.Weil.Lift
section GrhPort2

/-!
# Theta lifts of forms: products of minors, edges, arrows between spaces of forms

This file studies theta lifts between spaces of automorphic forms on unitary groups. Over the reals,
`Ω` assigns operators on a Fock space to the points of a pair of real unitary groups, and `e`, `e'`
are kernels on the two groups; the forms of parameter `l` are those of type `New.typeKernel l s`. A
half edge relates `e` to `e'` through a Fock vector `Φ` and its lifts; an edge does so in both
directions. Edges together with finite data give arrows, data for which the global lift sends forms
to forms. The lift is equivariant under the finite points. The transposed lift is the lift for the
swapped kernel, and the descent `y' ↦ conj (transposed lift of conj y')` is the adjoint of the lift.

## Main definitions and results

* `New.isJointHighest_prod_det_pow_staircaseWeight`: a product of powers of nested minors, one nest
  for each sign, is nonzero, harmonic for both groups, and a highest weight vector for the rows and
  for the columns.
* `New.ParamsCorrespond`, `New.jointHarmonic`: parameters `l`, `l'` that correspond at every
  infinite place, and a chosen product of joint harmonics (`New.IsJointHarmonic`) for them.
* `New.IsHalfEdge`, `New.IsEdge`: `e` is a cusp kernel, and the integral of `⟨Φ, Ω (x, 1) Φ⟩`
  against `conj e` is not zero. The lift with `Φ` of a form of type `e` is a form of type `e'` once
  it has a level. The lift with each polynomial Fock vector is a real convolution of it. An edge has
  this both ways.
* `New.ParamsCorrespond.isEdge_jointHarmonic`: for corresponding parameters the chosen product is
  an edge for the real Weil representation.
* `New.formLift`, `New.IsArrow`: the lift on forms, and the data φ for which it sends forms of type
  e to forms of type e'.
* `New.IsEdge.isArrow`, `New.IsEdge.isForm_star_lift_swap`: an edge tensored with any finite datum
  gives arrows in both directions, and the descent sends forms of type e' to forms of type e.

Notions from other files:
* `New.Space`, `New.Space.lift`: a hermitian space with a point, given by a matrix J over E and x in
  GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places; the theta
  lift h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg of y with datum φ.
* `New.Space.IsForm`, `New.typeKernel`: a form of type e is a bounded automorphic function that
  right convolution (`New.realConv`) with e fixes; `typeKernel l s` is the product over the infinite
  places of the kernels `dsKernel` with parameters l.
* `New.Fock.fockSpace`, `New.Fock.polyVector`, `New.Fock.piTensor`: the Fock space on ℂ^ι with its
  L¹ norm, the vector (polynomial times Gaussian) of a polynomial, and the product of Fock vectors
  in separate variables.
* `New.integratedRep`: for a representation π of U(diag ε) by bounded operators and a function f,
  the operator π(f) with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

## Relation to the literature

Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
-/

noncomputable section

/-!
## Products of minors

Explicit harmonic highest vectors in the polynomial (Fock) model: polynomials in variables
`X (a, c)`, with rows `a : n`, all of sign `1`, and columns `c : r` of signs `s c`.
-/

section Staircase

open Finset Function Fin Equiv Fintype

/-- The weight at the column `c` of the staircase with `k η j` minors of size `j` and sign `η`,
where `o c` is the place of `c` among the columns of its sign. The first term is the weight of
the vacuum for the columns; it equals `γ + card n` if `s c = -1` and `γ` if `s c = 1`. The sum
counts the minors of sign `s c` and size `j < card n` that contain the column `c`, those with
`o c < j`. -/
def New.staircaseWeight (n : Type) [Fintype n] {r : Type} (s : r → ℤˣ) (o : r → ℕ)
    (k : ℤˣ → ℕ → ℕ) (γ : ℤ) (c : r) : ℤ :=
  (FockDualPair.std (R := n) 1 s 0 γ).swap.vacuumWeight (s c) -
    s c * ∑ j ∈ Ioo (o c) (Fintype.card n), k (s c) j

/-- The matrix of variables on the first `p` rows and columns for the sign `η`. Its entry `(i, j)`
is the sum of the `X (a, c)` over the rows `a` at place `i` in the decreasing order of `η • l'` and
the columns `c` of sign `η` with `o c = j`. There is at most one such pair `(a, c)` if `l'` is
injective and `o` is injective on the columns of sign `η`. -/
def New.staircaseBlock {r n : Type} [Fintype r] [Fintype n] (s : r → ℤˣ) (o : r → ℕ) (l' : n → ℤ)
    (η : ℤˣ) (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (n × r) ℂ) :=
  Matrix.of fun i j : Fin p ↦ ∑ a : n, ∑ c : r,
    if decreasingPosition (η.val • l') a = i ∧ s c = η ∧ o c = j.val then .X (a, c) else 0

/-- Counting layers. For each sign `η` and size `p < N` take `k η p` layers, with places
`0, …, p - 1`. The layers of sign `η` that have the place `m η` are those of size `p > m η`. So the
sum of a weight `w η` over all such layers is the sum of `w η` times their number. -/
theorem New.sum_sigma_filter_eq_sum_mul_sum_Ioo (N : ℕ) (k : ℤˣ → ℕ → ℕ) (m : ℤˣ → ℕ) (w : ℤˣ → ℤ) :
    ∑ t : (Σ η : ℤˣ, Σ p : Fin N, Fin (k η p)), ∑ i : Fin t.2.1 with m t.1 = i.val, w t.1 =
      ∑ η : ℤˣ, w η * ∑ j ∈ Ioo (m η) N, k η j := by
  have h_card (a p : ℕ) : #{i : Fin p | a = i.val} = if a < p then 1 else 0 := by
    simpa using Fin.sum_univ_eq_sum_range (fun i ↦ if a = i then (1 : ℕ) else 0) p
  have h_Ioo (a : ℕ) : Ioo a N = map valEmbedding {j : Fin N | a < j} := by
    simp [Finset.ext_iff, exists_iff]
  simp only [Fintype.sum_sigma, Finset.sum_const, h_card, h_Ioo]
  simp [sum_filter, mul_sum, mul_comm]

/-- For injective `l`, number the columns `c` of sign `η` by decreasing `η * l c`: the number `o c`
of columns of the same sign that come before `c` is a bijection onto an initial segment of `ℕ`. -/
theorem New.exists_equiv_fin_eq_card_filter_lt {r : Type} [Fintype r] [DecidableEq r] {s : r → ℤˣ}
    {l : r → ℤ} (hl : Injective l) {o : r → ℕ}
    (ho : ∀ c : r, o c = #{d : r | s d = s c ∧ s c * l c < s c * l d}) (η : ℤˣ) :
    ∃ f : {c : r // s c = η} ≃ Fin (card {c : r // s c = η}),
      ∀ c : {c : r // s c = η}, f c = o c := by
  have h_inj : Injective fun c : {c : r // s c = η} ↦ η * l c :=
    (mul_right_injective₀ η.ne_zero).comp (hl.comp Subtype.val_injective)
  refine (exists_equiv_decreasingPosition h_inj).imp fun f hf c ↦ ?_
  rw [← (hf c).left, ho, decreasingPosition, ← card_map (.subtype _)]
  exact congrArg Finset.card (Finset.ext fun d ↦ by simp [c.prop, and_comm])

/-- For injective `l` and a sign `η`, the position of a row in the decreasing order of `η • l` is a
bijection onto `Fin (card n)`, and the position for `-η` is the reversed one. -/
theorem New.exists_equiv_decreasingPosition_smul {n : Type} [Fintype n] [DecidableEq n] {l : n → ℤ}
    (hl : Injective l) (η : ℤˣ) :
    ∃ u : n ≃ Fin (Fintype.card n), ∀ a : n,
      decreasingPosition (η.val • l) a = u a ∧ decreasingPosition ((-η).val • l) a = (u a).rev := by
  rw [Units.val_neg, neg_smul]
  exact exists_equiv_decreasingPosition fun a b h ↦ hl (mul_left_cancel₀ η.ne_zero h)

/-- Layers of opposite signs share no row. Let `x η` be the place of a row among `N` places in the
order of sign `η`, the order for `-η` being the reverse. Assume that `k 1 i = 0` or `k (-1) j = 0`
whenever `N < i + j`. If `k η p ≠ 0`, `k μ q ≠ 0`, `x η < p` and `x μ < q`, then `η = μ`. -/
theorem New.sign_eq_of_ne_zero_of_lt {N : ℕ} {k : ℤˣ → ℕ → ℕ}
    (hk_fit : ∀ i j : ℕ, N < i + j → k 1 i = 0 ∨ k (-1) j = 0) {x : ℤˣ → Fin N}
    (hx : ∀ η : ℤˣ, x (-η) = (x η).rev) {η μ : ℤˣ} {p q : ℕ} (hp : k η p ≠ 0) (hq : k μ q ≠ 0)
    (hxp : x η < p) (hxq : x μ < q) : η = μ := by
  -- For opposite signs the two places add up to `N - 1`, so `N < p + q`.
  have h_sum : (x (-1) : ℕ) + x 1 + 1 = N := by grind
  rcases Int.units_eq_one_or η with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
    grind

/-- Order the rows by decreasing `η • l'` and the columns of sign `η` by decreasing `η • l` (`l`,
`l'` injective); `decreasingPosition (η • l') a` is the place of the row `a` and `o c` the place of
the column `c`. Take the product over `η = ±1` and `p < card n` of the `k η p`-th power of the minor
on the first `p` rows and columns for `η`. Assume that `k η p = 0` if there are fewer than `p`
columns of sign `η` and `p < card n`, and that `k 1 i = 0` or `k (-1) j = 0` whenever
`i + j > card n`. Let `ν a` be the weight of the vacuum at the rows plus the sum over `η` of `η`
times the number of minors of sign `η` that contain the row `a`. `FockDualPair.std 1 s γ γ'` has
rows `n`, columns `r` of signs `s`, and shifts `γ`, `γ' + card n`. `staircaseWeight` at `c` combines
the column vacuum weight (`γ' + card n` if `s c = -1`, else `γ'`) with the count of minors of sign
`s c` containing `c`. Then the product satisfies `New.FockDualPair.IsJointHighest`: it is nonzero,
harmonic for both groups, highest of weight `ν` for the rows, ordered by `l'`, and highest of weight
`New.staircaseWeight` for the columns, ordered by `-l`. -/
theorem New.isJointHighest_prod_det_pow_staircaseWeight {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {s : r → ℤˣ} {γ γ' : ℤ} {ν : n → ℤ} {l : r → ℤ} {l' : n → ℤ}
    (hl : Injective l) (hl' : Injective l') {o : r → ℕ}
    (ho : ∀ c : r, o c = #{d : r | s d = s c ∧ s c * l c < s c * l d}) (k : ℤˣ → ℕ → ℕ)
    (hk_cols : ∀ (η : ℤˣ) (i : ℕ), card {c : r // s c = η} < i → i < card n → k η i = 0)
    (hk_fit : ∀ i j : ℕ, card n < i + j → k 1 i = 0 ∨ k (-1) j = 0)
    (hν : ∀ a : n, ν a = (FockDualPair.std (R := n) 1 s γ γ').vacuumWeight 1 +
      ∑ η : ℤˣ, η.val * ∑ j ∈ Ioo (decreasingPosition (η.val • l') a) (card n), k η j) :
    (FockDualPair.std 1 s γ γ').IsJointHighest l' (-l)
      (∏ η : ℤˣ, ∏ p : Fin (card n), (staircaseBlock s o l' η p).det ^ k η p)
      ν (staircaseWeight n s o k γ') := by
  -- The product runs over layers `t = (η, p, copy)`; `IsLayering.isJointHighest_of_eq_prod_det`
  -- applies once the rows and the columns both satisfy `IsLayering`.
  -- `u η` numbers the rows in the order of `η • l'`, and `f η` the columns of sign `η` by `o`.
  have h_number_rows (η : ℤˣ) : ∃ u : n ≃ Fin (card n), ∀ a : n,
      decreasingPosition (η.val • l') a = u a ∧ decreasingPosition ((-η).val • l') a = (u a).rev :=
    exists_equiv_decreasingPosition_smul hl' η
  have h_number_cols (η : ℤˣ) : ∃ f : {c : r // s c = η} ≃ Fin (card {c : r // s c = η}),
      ∀ c : {c : r // s c = η}, f c = o c := exists_equiv_fin_eq_card_filter_lt hl ho η
  choose u hu hu_neg using h_number_rows
  choose f hf using h_number_cols
  have hu_rev (a : n) (η : ℤˣ) : u (-η) a = (u η a).rev := Fin.ext (by rw [← hu, hu_neg])
  -- Row `i` and column `i` of a layer of sign `η` are those at place `i` in the two orders. Place
  -- `i < p` exists among the columns of sign `η` by `hk_cols`, as `k η p ≠ 0` for a layer.
  have h_place (t : Σ η : ℤˣ, Σ p : Fin (card n), Fin (k η p)) (i : Fin t.2.1) : ∃ (a : n) (c : r),
      (∀ b : n, a = b ↔ u t.1 b = i.val) ∧ ∀ d : r, c = d ↔ s d = t.1 ∧ o d = i := by
    obtain ⟨η, p, copy⟩ := t
    have hp : p ≤ card {c : r // s c = η} := not_lt.1 fun h ↦ copy.pos.ne' (hk_cols η p h p.is_lt)
    refine ⟨(u η).symm ⟨i, i.is_lt.trans p.is_lt⟩, (f η).symm ⟨i, i.is_lt.trans_le hp⟩,
      fun b ↦ by rw [symm_apply_eq, Fin.ext_iff, eq_comm], fun d ↦ ?_⟩
    simp only [Subtype.coe_eq_iff, symm_apply_eq, Fin.ext_iff, hf, exists_prop, eq_comm (a := o d)]
  choose ρ κ hρ hκ using h_place
  have h_at (t : Σ η : ℤˣ, Σ p : Fin (card n), Fin (k η p)) (i : Fin t.2.1) :
      u t.1 (ρ t i) = i.val ∧ s (κ t i) = t.1 ∧ o (κ t i) = i := by simp [← hρ, ← hκ]
  have h_rows : IsLayering (FockDualPair.std 1 s γ γ') l' ν ρ κ := by
    refine ⟨fun t i j h_row ↦ ?_, ?_, fun t i a _ h_out ↦ ?_, fun a ↦ ?_⟩
    · exact Fin.ext (by rw [← (h_at t i).left, h_row, (h_at t j).left])
    · -- Layers that share a row have the same sign.
      rintro ⟨η, p, copy⟩ ⟨μ, q, copy'⟩ i j i' j' h_row
      set a : n := ρ ⟨η, p, copy⟩ i
      have h_lt : u η a < p.val := ((hρ _ i a).1 rfl).trans_lt i.is_lt
      have h_lt' : u μ a < q.val := ((hρ _ j a).1 h_row.symm).trans_lt j.is_lt
      simpa [h_at] using
        sign_eq_of_ne_zero_of_lt (x := (u · a)) hk_fit (hu_rev a) copy.pos.ne' copy'.pos.ne' h_lt
          h_lt'
    · -- A row further out has a smaller place, so it is in the layer too.
      have h_lt : t.1 * l' (ρ t i) < t.1 * l' a := by simpa [h_at, mul_sub, pairSign] using h_out
      have h_le : (u t.1 a : ℕ) ≤ u t.1 (ρ t i) := by
        simpa only [← hu, decreasingPosition] using card_le_card fun b ↦ by simpa using h_lt.trans
      exact ⟨⟨u t.1 a, (h_le.trans_eq (h_at t i).left).trans_lt i.is_lt⟩, (hρ t _ a).2 rfl⟩
    · -- The row `a` lies in the layers of sign `η` that have the place `u η a`.
      simp_rw [hν, hu, ← sum_sigma_filter_eq_sum_mul_sum_Ioo, hρ, FockDualPair.varSign, pairSign,
        h_at]
      simp
  -- The same for the columns; the condition on signs is trivial, as all rows have sign `1`.
  have h_cols :
      IsLayering (FockDualPair.std 1 s γ γ').swap (-l) (staircaseWeight n s o k γ') κ ρ := by
    refine ⟨fun t i j h_col ↦ ?_, by simp, fun t i c h_sign h_out ↦ ?_, fun c ↦ ?_⟩
    · exact Fin.ext (by rw [← (h_at t i).right.right, h_col, (h_at t j).right.right])
    · obtain ⟨-, h_sign_layer, h_place_layer⟩ := h_at t i
      have h_lt : s c * l (κ t i) < s c * l c := by simpa [h_sign, mul_add, pairSign] using h_out
      have h_le : o c ≤ o (κ t i) := by
        simpa only [ho] using card_le_card (monotone_filter_right _ (by grind))
      exact ⟨⟨o c, by lia⟩, (hκ t _ c).2 ⟨h_sign.trans h_sign_layer, rfl⟩⟩
    · -- Only the layers of sign `s c` contain the column `c`, each with the sign `-s c`.
      have h_count : -(s c * ∑ j ∈ Ioo (o c) (card n), k (s c) j : ℤ) =
          ∑ η : ℤˣ, (if s c = η then -(s c).val else 0) * ∑ j ∈ Ioo (o c) (card n), k η j := by
        simp only [ite_mul, zero_mul, Fintype.sum_ite_eq, neg_mul]
      rw [staircaseWeight, sub_eq_add_neg, h_count,
        ← sum_sigma_filter_eq_sum_mul_sum_Ioo _ k fun _ ↦ o c]
      refine congrArg _ (sum_congr rfl fun t _ ↦ ?_)
      by_cases h_sign : s c = t.1 <;> simp [hκ, h_sign, pairSign]
  refine h_rows.isJointHighest_of_eq_prod_det h_cols ?_
  -- The `(i, j)` entry of the block of `t` is the variable at row `ρ t i` and column `κ t j`.
  simp_rw [staircaseBlock, ← Fin.prod_const, ← Fintype.prod_sigma', hu, ← hρ, ← hκ]
  simp only [ite_and, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, refl_apply]

end Staircase

namespace New

/-!
## Edges: archimedean data for theta lifts

* `New.isHalfEdge_of_oscillatorPair`: a tensor product of joint harmonics for oscillator pairs is a
  half edge.
-/

section Edge

open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fock Fintype Norms.L2Operator
  Complex CompactlySupported Set Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-! ### Corresponding parameters and the chosen joint harmonic -/

/-- `-l` if `d` is true and `l` otherwise: the parameter of the forms of type `l`, or, if `d` is
true, of their conjugates. -/
abbrev negIf {α : Type*} [Neg α] (d : Bool) (l : α) : α := match d with
  | true => -l
  | false => l

theorem negIf_true {α : Type*} [Neg α] (l : α) : negIf true l = -l := rfl

theorem negIf_false {α : Type*} [Neg α] (l : α) : negIf false l = l := rfl

/-- The doubled parameters l for the signs s : n → ℤˣ and l' for the signs t : n' → ℤˣ correspond:
at each infinite place w they satisfy the block rule (`New.IsBlockRule`) for the weights γ w and γ'
w. -/
def ParamsCorrespond (s : n → ℤˣ) (t : n' → ℤˣ) : Prop :=
  ∀ w : InfinitePlace E, IsBlockRule (γ w) (γ' w) (toHCParam s (l w)) (toHCParam t (l' w))

/-- A chosen joint harmonic polynomial at the place `w` for the signs `t`, `s`, the weights `γ w`,
`-γ' w` and the parameters `l' w`, `-l w`; an arbitrary polynomial if none exists. See
`isJointHarmonic_jointHarmonicAt`. -/
def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) : MvPolynomial (n' × n) ℂ :=
  Classical.epsilon (IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w))

/-- The product over the infinite places `w` of the chosen polynomials `jointHarmonicAt`, each in
the variables of `w`. -/
def jointHarmonic {E : Type} [Field E] [NumberField E] (γ γ' : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (s : n → ℤˣ) (t : n' → ℤˣ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, rename (w, ·) (jointHarmonicAt γ γ' l l' s t w)

variable {γ γ' l l'}

section Correspond

omit [CMType E] [WeilData E]

section

omit [DecidableEq n] [DecidableEq n']

/-- If the parameters `l` (signs `s`) and `l'` (signs `t`) correspond for the weights `γ`, `γ'`,
then `l' w` and `-l w` match (`New.IsMatch`) for the standard dual pair data at each place `w`. -/
theorem ParamsCorrespond.isMatch (h_corr : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w) := isBlockRule_iff_isMatch.1 (h_corr w)

/-- The correspondence of parameters is symmetric: if `l`, `l'` correspond for the signs `s`, `t`
and the weights `γ`, `γ'`, then `l'`, `l` correspond for `t`, `s` and `γ'`, `γ`. -/
theorem ParamsCorrespond.symm (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := fun w ↦ (h_corr w).symm

/-- If `l`, `l'` correspond for the signs `s`, `t` and the weights `γ`, `γ'`, then `-l`, `-l'`
correspond for the signs `-s`, `t` and the weights `card n - γ`, `card n' - γ'`. -/
theorem ParamsCorrespond.neg (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (card n - γ ·) (card n' - γ' ·) (-l) (-l') (-s) t := fun w ↦ (h_corr w).neg

end

/-- Let `w` be an infinite place of `E`. Suppose the doubled parameters `l' w` and `-l w` match
(`New.IsMatch`) for the standard dual pair datum `.std t s (γ w) (-γ' w)`, which has rows with signs
`t`, columns with signs `s`, and weights `γ w` and `-γ' w`. Then the chosen polynomial
`jointHarmonicAt γ γ' l l' s t w` is a joint harmonic for this datum (`New.IsJointHarmonic`): it is
nonzero, highest for the row and column actions with the weights of the two lowest `K`-types, and
termwise harmonic for the datum and for its swap. -/
theorem isJointHarmonic_jointHarmonicAt {w : InfinitePlace E}
    (h_match : IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w)) :
    IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (jointHarmonicAt γ γ' l l' s t w) :=
  Classical.epsilon_spec h_match.exists_isJointHarmonic

end Correspond

variable {E : Type} [Field E] [NumberField E] {γ γ' : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ} in
/-- Let the doubled parameters `l` (for the signs `s`) and `l'` (for the signs `t`) correspond for
the weights `γ`, `γ'`. For each infinite place w, let `P w` be a joint harmonic for the standard
dual pair `.std t s (γ w) (-γ' w)` with parameters `l' w` and `-l w`. Then the product over w of the
`P w`, with the variables of `P w` renamed to those of the place w, is a scalar multiple of
`jointHarmonic γ γ' l l' s t`. -/
theorem ParamsCorrespond.prod_eq_smul_jointHarmonic (h_corr : ParamsCorrespond γ γ' l l' s t)
    (P : InfinitePlace E → MvPolynomial (n' × n) ℂ)
    (hP : ∀ w : InfinitePlace E, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (P w)) :
    ∃ c : ℂ, ∏ w : InfinitePlace E, rename (Prod.mk w) (P w) = c • jointHarmonic γ γ' l l' s t := by
  have h_local (w : InfinitePlace E) : ∃ c : ℂ, P w = c • jointHarmonicAt γ γ' l l' s t w := by
    obtain ⟨-, ⟨-, h_cols⟩, h_harm, h_rows, h_harm_swap⟩ := (hP w).isJointHighest
    exact (isJointHarmonic_jointHarmonicAt (h_corr.isMatch w)).exists_eq_smul_of_row_weight h_harm
      h_harm_swap h_rows h_cols
  choose c hc using h_local
  exact ⟨∏ w, c w, by simp [jointHarmonic, hc, map_smul, Finset.prod_smul]⟩

/-- The real points of the two groups act through `Ω` on the real vector `v` of a datum
`V.integrated v f` and leave its finite part `f` alone. -/
def ThetaKernel.HasRealPart {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
    (Θ : ThetaKernel (𝒮 V) S T)
    (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η)) : Prop :=
  ∀ (x : GInf E s) (y : GInf E t) (v : fockSpace (realSigns E η)) (f : 𝒮 V),
    Θ.ω ((x, 1), (y, 1)) (V.integrated v f) = V.integrated (Ω (x, y) v) f

/-- Half an edge from `e` to `e'`: `e` is a cusp kernel of order `0`, and the integral of
`⟨Φ, Ω (x, 1) Φ⟩` against `conj e / e 1` is not zero. For a theta kernel whose real points act
through `Ω` (`ThetaKernel.HasRealPart`) and a form of type `e`, the lift with `Φ`
is a form of type `e'` as soon as it has a level. For each polynomial Fock vector `v` there is one
continuous `α` of compact support such that, for all these kernels and forms, the lift with `v` is
the real convolution with `α` of the lift with `Φ`. -/
structure IsHalfEdge : Prop where
  /-- `e` is a cusp kernel of order `0`. -/
  isCuspKernel_source : IsCuspKernel 0 e
  /-- The zeta integral of `Φ` against `conj e`, normalised by `e 1`, is not zero. -/
  zetaIntegral_ne_zero : ∫ x : GInf E s, fockInner Φ (Ω (x, 1) Φ) * (conj (e x) / e 1) ≠ 0
  /-- The lift with `Φ` of a form `y` of type `e` is a form of type `e'` if it has a level. -/
  isForm_lift {V : Space E ι η} {S : Space E n s} {T : Space E n' t} {y : G E s → ℂ} {f : 𝒮 V}
    (Θ : ThetaKernel (𝒮 V) S T) (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm e y)
    (K : OpenSubgroup (Gf E n')) (h_level : HasLevel (S.lift Θ (V.integrated Φ f) y) K) :
    T.IsForm e' (S.lift Θ (V.integrated Φ f) y)
  /-- Every Fock polynomial `v` has a continuous function `α` of compact support such that the lift
  with `v` of any form `y` of type `e` is the convolution with `α` of the lift with `Φ`. -/
  exists_lift_eq_realConv (v : fockSpace (realSigns E η))
    (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T), Θ.HasRealPart Ω → S.IsForm e y →
      S.lift Θ (V.integrated v f) y = realConv α (S.lift Θ (V.integrated Φ f) y)

variable {Ω e e' Φ} in
/-- Let `Φ` be a half edge for `Ω` from `e` to `e'`, and let `v` be a polynomial Fock vector. There
is one compactly supported `α` on `GInf E t` with the following property. Take any spaces `V`, `S`,
`T`, any theta kernel `Θ` with `Θ.ω ((x, 1), (x', 1))` acting on `V.integrated u f'` as `Ω (x, x')`
acts on `u`, any `f`, and any form `y` of type `e` (bounded automorphic, fixed by convolution with
`e` if `e` is integrable). Then the lift `F` of `y` with `V.integrated Φ f` is a form of type `e'`
if it has a level, and the lift with `V.integrated v f` is `realConv α F`. -/
theorem IsHalfEdge.lift_isForm_and_eq_realConv (h_edge : IsHalfEdge Ω e e' Φ)
    (v : fockSpace (realSigns E η)) (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T),
      (∀ (x : GInf E s) (x' : GInf E t) (u : fockSpace (realSigns E η)) (f' : 𝒮 V),
        Θ.ω ((x, 1), (x', 1)) (V.integrated u f') = V.integrated (Ω (x, x') u) f') →
      S.IsForm e y →
      let F : G E t → ℂ := S.lift Θ (V.integrated Φ f) y
      (∀ K : OpenSubgroup (Gf E n'), HasLevel F K → T.IsForm e' F) ∧
        S.lift Θ (V.integrated v f) y = realConv α F := by
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv v hv
  exact ⟨α, fun Θ hΘ hy ↦ ⟨h_edge.isForm_lift Θ hΘ hy, hα Θ hΘ hy⟩⟩

/-- Φ is a half edge for Ω with kernels e, e', and also for Ω with its two groups exchanged with
kernels conj(e'), conj(e). -/
structure IsEdge extends IsHalfEdge Ω e e' Φ where
  /-- With the two groups exchanged, `Φ` is a half edge from `conj e'` to `conj e`. -/
  swapped : IsHalfEdge (Ω ·.swap) (Star.star e') (Star.star e) Φ

variable {Ω}

/-! ### Products of joint harmonics are edges -/

section Oscillator

variable {π : InfinitePlace E → USign s →* fockSpace η →L[ℂ] fockSpace η}
  {π' : InfinitePlace E → USign t →* fockSpace η →L[ℂ] fockSpace η}
  {Φ : InfinitePlace E → MvPolynomial ι ℂ} [Nonempty n]

section

omit [WeilData E]

/-- Let `π w` be unitary representations of growth `A` of the unitary group of signs `s : n → ℤˣ` on
the Fock space of signs `η : ι → ℤˣ`, let `k w` be continuous functions with integrable moment of
order `A`, and let `T` be a continuous linear map from `fockSpace (realSigns E η)` to a Banach space
`X`, and let `v w` be vectors of `fockSpace η`. The integral over the real points `x : GInf E s` of
the image under `T` of the pure tensor (`piTensor`) of the vectors `k w (x w) • π w (x w) (v w)`
converges, and equals the image under `T` of the pure tensor of the local integrals
`integratedRep (π w) (k w) (v w)`. -/
theorem integral_piTensor_eq_integratedRep {A : ℕ}
    (hπ : ∀ w : InfinitePlace E, IsUnitaryRep A (π w) fockInner)
    (k : InfinitePlace E → USign s → ℂ) (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (hk : ∀ w : InfinitePlace E, Integrable fun g : USign s ↦ k w g * ‖(g : Matrix n n ℂ)‖ ^ A)
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : fockSpace (realSigns E η) →L[ℂ] X) :
    let F (x : GInf E s) : X := T (piTensor fun w : InfinitePlace E ↦ k w (x w) • π w (x w) (v w))
    Integrable F ∧ ∫ x : GInf E s, F x =
      T (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (k w) (v w)) := by
  -- Bound the integrand by a product of integrable functions of one place each; then evaluate at a
  -- point `z`, where the integral of a product over the places is the product of the integrals.
  have π_cont (w : InfinitePlace E) (x : fockSpace η) : Continuous (π w · x) := (hπ w).continuous x
  let F₀ (x : GInf E s) : fockSpace (realSigns E η) := piTensor fun w ↦ k w (x w) • π w (x w) (v w)
  have h_factor (w : InfinitePlace E) : Integrable fun g : USign s ↦ ‖k w g • π w g (v w)‖ :=
    (integrable_smul_rep (hπ w) (hk w) (v w)).norm
  have F₀_int : Integrable F₀ := ((Integrable.fintype_prod h_factor).const_mul _).mono'
    (by fun_prop) (.of_forall fun _ ↦ piTensor.le_opNorm _)
  have F₀_eq : ∫ x, F₀ x = piTensor fun w ↦ integratedRep (π w) (k w) (v w) := ext fun z ↦ by
    -- the value of `piTensor` at `z` is the product of the values of its factors
    let ev (w : InfinitePlace E) : fockSpace η →L[ℂ] ℂ := valueAt fun i ↦ z (w, i)
    calc (∫ x, F₀ x) z = ∫ x : GInf E s, ∏ w, k w (x w) • ev w (π w (x w) (v w)) :=
        ((valueAt z).integral_comp_comm F₀_int).symm
      _ = ∏ w, ∫ g, k w g • ev w (π w g (v w)) :=
        integral_fintype_prod_eq_prod fun w g ↦ k w g • ev w (π w g (v w))
      _ = ∏ w, ev w (integratedRep (π w) (k w) (v w)) := by
        simp only [map_integratedRep (hπ _) (hk _)]
  exact ⟨T.integrable_comp F₀_int, (T.integral_comp_comm F₀_int).trans (congrArg T F₀_eq)⟩

/-- Let `Ω (x, 1)` act on pure tensors place by place through the oscillator pairs `π w`, `π' w` for
the dual pair data `T w`, and let joint harmonics `Φ w` for the parameters `l w`, `l' w` exist. Here
`typeKernel l s` is the product over the places of the kernels `dsKernel (l w)`, each the formal
degree times the conjugate discrete series coefficient. For a continuous linear `L`,
`x ↦ typeKernel l s x • L (Ω (x, 1) v)` is integrable at a pure tensor `v`, and its integral is `L`
of the tensor of the vectors `π w (dsKernel (l w)) (v w)`, where `π w (f)` is the operator
`∫ f(g) π w g dg`. -/
theorem integral_typeKernel_smul_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (L : fockSpace (realSigns E η) →L[ℂ] X) :
    Integrable (fun x : GInf E s ↦ typeKernel l s x • L (Ω (x, 1) (piTensor v))) ∧
      ∫ x : GInf E s, typeKernel l s x • L (Ω (x, 1) (piTensor v)) =
        L (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) := by
  have h_moment (w : InfinitePlace E) :
      Integrable fun g : USign s ↦ dsKernel (l w) g * ‖(g : Matrix n n ℂ)‖ ^ card ι :=
    ((hΦ w).hasLargeGap le_rfl).integrable_dsKernel_mul_norm_pow _ (Nat.le_succ _)
  -- `typeKernel l s x` is the product of the scalars `dsKernel (l w) (x w)`.
  simpa [← hΩ_left, ContinuousMultilinearMap.map_smul_univ] using
    integral_piTensor_eq_integratedRep (fun w ↦ (hp w).unitary_rep) _ (by fun_prop) h_moment v L

omit [DecidableEq ι] in
/-- If the parameters `l w`, `l' w` have joint harmonics, the kernel of type `-l` is a cusp
kernel. -/
theorem isCuspKernel_typeKernel_neg_of_isJointHarmonic {T : InfinitePlace E → FockDualPair s t ι}
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w)) :
    IsCuspKernel 0 (typeKernel (-l) s) :=
  isCuspKernel_typeKernel (l := -l) fun w ↦ ((hΦ w).hasLargeGap (Nat.zero_le _)).neg

end

/-- The lift of a form of type `-l` sees only the part of type `l` of the real vector. Here
`Ω (x, 1)` acts on pure tensors through the oscillator pairs `π w`, `π' w`, joint harmonics for
`l w`, `l' w` exist, and the real points act through `Ω` on the theta kernel: the lift with a pure
tensor is unchanged when each factor is replaced by its projection `π w (dsKernel (l w))`. -/
theorem lift_piTensor_integratedRep {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    (v : InfinitePlace E → fockSpace η) (f : 𝒮 V) (g : G E t) :
    S.lift Θ (V.integrated (piTensor
      fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) f) y g =
      S.lift Θ (V.integrated (piTensor v) f) y g := by
  -- Insert `y = realConv e y` for `e = typeKernel (-l) s` and move the real variable to the datum.
  let e : GInf E s → ℂ := typeKernel (-l) s
  let φ : 𝒮 V := V.integrated (piTensor v) f
  have cusp : IsCuspKernel 0 e := isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ
  have y_cont : Continuous y := hy.continuous
  have e_inv (x : GInf E s) : typeKernel l s x⁻¹ = e x := by
    simp [e, typeKernel, ((hΦ _).hasLargeGap le_rfl).isIdempotentKernel_dsKernel.apply_inv,
      ← conj_dsKernel_neg (hΦ _).hasGap_row]
  have h_real (x : GInf E s) : V.integrated (Ω (x, 1) (piTensor v)) f = Θ.ω ((x, 1), 1) φ :=
    (hΘ x 1 (piTensor v) f).symm
  -- At each point the lift is a continuous functional `L g` of the datum, with bounded integrand.
  obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (ψ : 𝒮 V) (g : G E t), S.lift Θ ψ y g = L g ψ :=
    Θ.exists_clm_lift (hy.mem_rapidFunctions cusp)
  obtain ⟨C, A, hC⟩ : ∃ (C : ℝ) (A : ℕ), ∀ (ψ : 𝒮 V) (a : G E s) (g : G E t),
      ‖Θ.θ (Θ.ω (a, g) ψ) * y a‖ ≤ S'.height g ^ A * |C| * ‖ψ‖ :=
    Θ.exists_norm_theta_mul_le (hy.mem_rapidFunctions cusp)
  -- The double integral converges absolutely, as `typeKernel l s x • ω (x, 1) φ` is integrable.
  have h_orbit : Integrable fun x : GInf E s ↦ typeKernel l s x • Θ.ω ((x, 1), 1) φ := by
    simpa only [ContinuousLinearMap.flip_apply, h_real] using
      (integral_typeKernel_smul_piTensor hp hΦ hΩ_left v (V.integrated.flip f)).1
  let F (x : GInf E s) (a : G E s) : ℂ := e x * (Θ.θ (Θ.ω (a, g) φ) * y (a * (x, 1)))
  have h_bound (x : GInf E s) (a : G E s) :
      ‖F x a‖ ≤ S'.height g ^ A * |C| * ‖typeKernel l s x⁻¹ • Θ.ω ((x⁻¹, 1), 1) φ‖ := by
    refine (hC _ (a * (x, 1)) g).trans' ?_
    simp [F, e_inv, Prod.mk_one_one, rep_apply_apply, mul_assoc]
  have h_int : Integrable F.uncurry (volume.prod S.quotMeasure) :=
    ((h_orbit.norm.comp_inv.const_mul _).comp_fst _).mono' (by fun_prop)
      (.of_forall fun p ↦ h_bound p.1 p.2)
  calc _ = ∫ x : GInf E s, typeKernel l s x * S.lift Θ (Θ.ω ((x, 1), 1) φ) y g := by
        simpa [hL, h_real] using
          (integral_typeKernel_smul_piTensor hp hΦ hΩ_left v (L g ∘L V.integrated.flip f)).2.symm
    _ = ∫ x : GInf E s, ∫ a : G E s, F x a ∂S.quotMeasure := by
        -- substitute `x⁻¹` for `x`, then move `(x⁻¹, 1)` from the datum to `y`
        rw [← integral_inv_eq_self]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have h_move : S.lift Θ (Θ.ω ((x⁻¹, 1), 1) φ) y = S.lift Θ φ fun a ↦ y (a * (x, 1)) := by
          simp [Θ.lift_omega_left hy.toIsAutomorphic]
        simp only [F, e_inv, h_move]
        simp only [Space.lift, integral_const_mul]
    _ = ∫ a : G E s, (∫ x : GInf E s, F x a) ∂S.quotMeasure := integral_integral_swap h_int
    _ = S.lift Θ φ (realConv e y) g := by
        simp only [F, Space.lift, realConv, ← integral_const_mul, mul_left_comm]
    _ = S.lift Θ φ y g := by rw [hy.realConv_eq cusp.integrable]

variable [Nonempty n']

/-- Let `Ω` act on pure tensors through the oscillator pairs `π w`, `π' w` and on the theta kernel
through its real points, let `y` be a form of type `-l`, and write `p w = π w (dsKernel (l w))`. Let
`k w` be continuous, with integrable moment of order `card ι`, and
`π' w (k w) (p w (Φ w)) = p w (v w)`. Fix a finite datum `f`. If `F` is the lift of `y` with
`V.integrated Φ₀ f`, where `Φ₀` is the tensor of the Fock vectors of the joint harmonics `Φ w`, then
`x ↦ (∏ w, k w (x w)) * F (g * (x, 1))` is integrable, and its integral is the lift of `y` with the
tensor of the `v w`, at `g`. -/
theorem integral_mul_lift_eq_lift_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ} {f : 𝒮 V}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    {k : InfinitePlace E → USign t → ℂ} {v : InfinitePlace E → fockSpace η}
    (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (k_int : ∀ w : InfinitePlace E,
      Integrable fun g : USign t ↦ k w g * ‖(g : Matrix n' n' ℂ)‖ ^ card ι)
    (hk_proj : ∀ w : InfinitePlace E, integratedRep (π' w) (k w)
      (integratedRep (π w) (dsKernel (l w)) (polyVector η (Φ w))) =
        integratedRep (π w) (dsKernel (l w)) (v w)) (g : G E t) :
    let F : G E t → ℂ :=
      S.lift Θ (V.integrated (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) f) y
    Integrable (fun x : GInf E t ↦ (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1))) ∧
      ∫ x : GInf E t, (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1)) =
        S.lift Θ (V.integrated (piTensor v) f) y g := by
  -- The lift sees only the projected vector, so this is the local identity under the lift.
  intro F
  let p (w : InfinitePlace E) : fockSpace η →L[ℂ] fockSpace η :=
    integratedRep (π w) (dsKernel (l w))
  obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (φ : 𝒮 V) (g : G E t), S.lift Θ φ y g = L g φ :=
    Θ.exists_clm_lift (hy.mem_rapidFunctions (isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ))
  let pΦ : fockSpace (realSigns E η) := piTensor fun w ↦ p w (polyVector η (Φ w))
  let M (x : GInf E t) : ℂ := (∏ w, k w (x w)) * L g (V.integrated (Ω (1, x) pΦ) f)
  have h_mean : Integrable M ∧ ∫ x, M x = L g (V.integrated (piTensor fun w ↦ p w (v w)) f) := by
    simpa [M, pΦ, p, hk_proj, hΩ_right, ContinuousMultilinearMap.map_smul_univ] using
      integral_piTensor_eq_integratedRep (fun w ↦ (hp w).column_rep.unitary_rep) k k_cont k_int
        (fun w ↦ p w (polyVector η (Φ w))) (L g ∘L V.integrated.flip f)
  -- Translating the lift by `(x, 1)` is acting on the real vector by `Ω (1, x)`.
  have h_translate (x : GInf E t) : F (g * (x, 1)) = L g (V.integrated (Ω (1, x) pΦ) f) :=
    calc F (g * (x, 1)) = S.lift Θ (V.integrated pΦ f) y (g * (x, 1)) :=
          (lift_piTensor_integratedRep hp hΦ hΩ_left Θ hΘ hy _ f _).symm
      _ = L g (V.integrated (Ω (1, x) pΦ) f) := by
          rw [lift_mul_right, ← hL, ← hΘ 1 x pΦ f, Prod.mk_one_one]
  have h_target : S.lift Θ (V.integrated (piTensor v) f) y g =
      L g (V.integrated (piTensor fun w ↦ p w (v w)) f) := by
    rw [← hL, lift_piTensor_integratedRep hp hΦ hΩ_left Θ hΘ hy]
  simpa only [h_translate, h_target] using h_mean

omit [WeilData E] in
/-- Let `s`, `t` be the signs of two real unitary groups over the infinite places of `E`. At each
place `w`, let `π w`, `π' w` be commuting oscillator representations of `U(diag s)`, `U(diag t)` on
the rows and columns of the dual pair data `T w`, and let `Φ w` be a joint harmonic for `T w` of
parameters `l w`, `l' w`. If `Ω (x, 1)` maps each pure tensor `⊗ v w` to `⊗ π w (x w) (v w)`, then
for `Φ₀ = ⊗ polyVector η (Φ w)` the integral over `GInf E s` of `⟨Φ₀, Ω (x, 1) Φ₀⟩ * conj
(typeKernel (-l) s x) / typeKernel (-l) s 1` is not zero. -/
theorem integral_fockInner_mul_typeKernel_ne_zero {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w)) :
    let Φ₀ : fockSpace (realSigns E η) := piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)
    ∫ x : GInf E s, fockInner Φ₀ (Ω (x, 1) Φ₀) *
      (conj (typeKernel (-l) s x) / typeKernel (-l) s 1) ≠ 0 := by
  -- Up to the normalisation, it is a product of local pairings, each with positive real part.
  intro Φ₀
  let pΦ (w : InfinitePlace E) : fockSpace η :=
    integratedRep (π w) (dsKernel (l w)) (polyVector η (Φ w))
  have h_conj (x : GInf E s) : conj (typeKernel (-l) s x) = typeKernel l s x := by
    simp [typeKernel, conj_dsKernel_neg (hΦ _).hasGap_row]
  have h_pairing : ∫ x : GInf E s, fockInner Φ₀ (Ω (x, 1) Φ₀) * typeKernel l s x =
      ∏ w, fockInner (polyVector η (Φ w)) (pΦ w) := by
    simpa only [smul_eq_mul, mul_comm, Φ₀, fockInner_piTensor] using
      (integral_typeKernel_smul_piTensor hp hΦ hΩ_left _ (fockInner Φ₀)).right
  simp_rw [h_conj, ← mul_div_assoc, integral_div, h_pairing]
  refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ ↦ ?_)
    (isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ).apply_one_ne_zero
  exact ne_zero_of_re_pos ((hp w).re_inner_integratedRep_pos (hΦ w))

/-- If `Ω` acts on pure tensors place by place through oscillator pairs (commuting oscillator
representations of the two groups), the tensor product of the Fock vectors of joint harmonics `Φ w`
for the parameters `l w`, `l' w` (nonzero polynomials, harmonic and highest for both groups) is a
half edge from the kernel of type `-l` to the kernel of type `l'`. -/
theorem isHalfEdge_of_oscillatorPair {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w)) :
    IsHalfEdge Ω (typeKernel (-l) s) (typeKernel l' t)
      (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) := by
  -- Let `p w` be the projection by the kernel of `l w`, which is `conj` of the kernel of `-l w`.
  -- Local identities `π' (k) p Φ = p v` make the lift with `v` the mean against `k` of the lift
  -- with `Φ` (`integral_mul_lift_eq_lift_piTensor`), so all reduces to local facts.
  let p (w : InfinitePlace E) : fockSpace η →L[ℂ] fockSpace η :=
    integratedRep (π w) (dsKernel (l w))
  have cusp : IsCuspKernel 0 (typeKernel (-l) s) :=
    isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ
  refine ⟨cusp, integral_fockInner_mul_typeKernel_ne_zero hp hΦ hΩ_left, ?_, ?_⟩
  · -- the kernel of `l'` fixes `p Φ`, hence the lift `F`, so `F` is a form of that type
    intro V S S' y f Θ hΘ hy K hK
    set F : G E t → ℂ := S.lift Θ (V.integrated (piTensor fun w ↦ polyVector η (Φ w)) f) y
    have h_gap (w : InfinitePlace E) : (toHCParam t (l' w)).HasLargeGap (card ι) :=
      (hΦ w).swap.hasLargeGap le_rfl
    have h_moment (w : InfinitePlace E) :
        Integrable fun g : USign t ↦ dsKernel (l' w) g * ‖(g : Matrix n' n' ℂ)‖ ^ card ι :=
      (h_gap w).integrable_dsKernel_mul_norm_pow (card ι) (Nat.le_succ _)
    have h_fix (g : G E t) : Integrable (fun x : GInf E t ↦ typeKernel l' t x * F (g * (x, 1))) ∧
        ∫ x : GInf E t, typeKernel l' t x * F (g * (x, 1)) = F g :=
      integral_mul_lift_eq_lift_piTensor hp hΦ hΩ_left hΩ_right Θ hΘ hy (by fun_prop) h_moment
        (fun w ↦ (hp w).integratedRep_integratedRep_eq_self (hΦ w) (h_moment w)
          (h_gap w).isIdempotentKernel_dsKernel.convolution_self) g
    have F_eq : realConv (typeKernel l' t) F = F := funext fun g ↦ (h_fix g).right
    rw [← F_eq]
    exact S'.isForm_realConv (isCuspKernel_typeKernel h_gap)
      ⟨Θ.continuous_lift (hy.mem_rapidFunctions cusp), Θ.fixesLeft_lift, K, hK⟩
      fun g ↦ (h_fix g).left
  · -- local bumps `g ↦ α a w g⁻¹` carry `p Φ` to `p` of the factor `v a w` of the monomial `a`
    let v (a : InfinitePlace E × ι →₀ ℕ) (w : InfinitePlace E) : fockSpace η :=
      polyVector η (monomial (a.curry w) 1)
    have local_bump (a : InfinitePlace E × ι →₀ ℕ) (w : InfinitePlace E) :
        ∃ α : DiscreteSeries.Bumps t,
        p w (v a w) = integratedRep (π' w) (fun g ↦ α.1.1 g⁻¹) (p w (polyVector η (Φ w))) :=
      (hp w).exists_bump_integratedRep_eq (hΦ w) _
    choose α hα using local_bump
    rintro _ ⟨P, rfl⟩
    refine ⟨∑ a ∈ P.support, P.coeff a • bumpProduct (α a),
      fun {V S S' y f} Θ hΘ hy ↦ funext fun g ↦ ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (φ : 𝒮 V) (g : G E t), S.lift Θ φ y g = L g φ :=
      Θ.exists_clm_lift (hy.mem_rapidFunctions cusp)
    let F : G E t → ℂ := S.lift Θ (V.integrated (piTensor fun w ↦ polyVector η (Φ w)) f) y
    have h_bump (a : InfinitePlace E × ι →₀ ℕ) :
        Integrable (fun x : GInf E t ↦ bumpProduct (α a) x * F (g * (x, 1))) ∧
        ∫ x : GInf E t, bumpProduct (α a) x * F (g * (x, 1)) =
          S.lift Θ (V.integrated (piTensor (v a)) f) y g :=
      integral_mul_lift_eq_lift_piTensor hp hΦ hΩ_left hΩ_right Θ hΘ hy (by fun_prop)
        (fun w ↦ DiscreteSeries.integrable_bump_inv_smul _ (α a w)) (fun w ↦ (hα a w).symm) g
    -- a monomial is a pure tensor, and both sides are linear in `P`
    calc S.lift Θ (V.integrated (polyVector (realSigns E η) P) f) y g
        = ∑ a ∈ P.support, P.coeff a * S.lift Θ (V.integrated (piTensor (v a)) f) y g := by
          conv_lhs => rw [P.as_sum]
          simp [v, hL, piTensor_polyVector, monomial_eq, C_mul', prod_prod_type]
      _ = realConv ⇑(∑ a ∈ P.support, P.coeff a • bumpProduct (α a)) F g := by
          simp [realConv, Finset.sum_mul, mul_assoc, integral_finsetSum, Integrable.const_mul,
            h_bump, integral_const_mul]

end Oscillator

/-- Let `s : n → ℤˣ`, `t : n' → ℤˣ` be the signs of two real unitary groups. At each infinite place
`w`, let `Φ w` be a joint harmonic for `FockDualPair.std t s (γ w) (-γ' w)` with parameters `l' w`,
`-l w`: a nonzero polynomial in variables indexed by `n' × n`, harmonic for both groups and, for
each group, highest of the weight of its lowest `K`-type. Then the Fock vector of the product of the
`Φ w`, each in the variables of `w`, is an edge for `realPairWeil γ γ'` from `typeKernel l s` to
`typeKernel l' t`. This means it is a half edge (`New.IsHalfEdge`, requiring in particular that the
integral of `⟨Φ, Ω (x, 1) Φ⟩` against `conj e / e 1` be nonzero) for these kernels, and also, with
the two groups exchanged, for their conjugates. -/
theorem isEdge_of_isJointHarmonic {Φ : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    [Nonempty n] [Nonempty n']
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t)
      ↑(∏ w : InfinitePlace E, rename (w, ·) (Φ w)) := by
  -- On pure tensors the two groups act place by place, through the oscillator pairs `π' w`, `π w`.
  let π (w : InfinitePlace E) :
      USign s →* fockSpace (homSigns s t) →L[ℂ] fockSpace (homSigns s t) :=
    detTwist ((pairHom t s).comp (MonoidHom.inl (USign s) (USign t))) (-γ' w)
  let π' (w : InfinitePlace E) :
      USign t →* fockSpace (homSigns s t) →L[ℂ] fockSpace (homSigns s t) :=
    detTwist ((pairHom t s).comp (MonoidHom.inr (USign s) (USign t))) (γ w)
  have h_pair (w : InfinitePlace E) : OscillatorPair (.std t s (γ w) (-γ' w)) (π' w) (π w) :=
    oscillatorPair_detTwist
  have hπ (v : InfinitePlace E → fockSpace (homSigns s t)) (x : GInf E s) :
      realPairWeil γ γ' (x, 1) (piTensor v) = piTensor fun w ↦ π w (x w) (v w) := by
    simp [π, realPairWeil, pairHomInf, realWeil_piTensor, ContinuousMultilinearMap.map_smul_univ]
  have hπ' (v : InfinitePlace E → fockSpace (homSigns s t)) (y : GInf E t) :
      realPairWeil γ γ' (1, y) (piTensor v) = piTensor fun w ↦ π' w (y w) (v w) := by
    simp [π', realPairWeil, pairHomInf, realWeil_piTensor, ContinuousMultilinearMap.map_smul_univ]
  rw [← piTensor_polyVector Φ]
  constructor
  · -- the half edge from `l` to `l'` comes from the swapped pair
    rw [← neg_neg l]
    exact isHalfEdge_of_oscillatorPair (fun w ↦ (h_pair w).swap) (fun w ↦ (hΦ w).swap) hπ hπ'
  · -- for the reverse one, conjugation changes the sign of the parameters
    have h_conj : Star.star (typeKernel l s) = typeKernel (-l) s :=
      funext fun x ↦ by simp [typeKernel, ← conj_dsKernel_neg (hΦ _).hasGap_column]
    have h_conj' : Star.star (typeKernel l' t) = typeKernel (-l') t :=
      funext fun y ↦ by simp [typeKernel, ← conj_dsKernel_neg (hΦ _).hasGap_row]
    rw [h_conj, h_conj']
    exact isHalfEdge_of_oscillatorPair h_pair hΦ hπ' hπ

/-- If `l`, `l'` correspond (the block rule holds at every infinite place), the Fock vector
`jointHarmonic` is an edge for the real Weil representation `realPairWeil γ γ'` from
`typeKernel l s` to `typeKernel l' t`. Here `jointHarmonic` is the product over places `w` of the
chosen polynomials `jointHarmonicAt`. Being an edge means a half edge for these kernels, and also
for the representation with its groups exchanged and the conjugate kernels in reverse order.
`typeKernel l s` is ∏_w (formal degree)·conj(discrete series coefficient) on U(diag s). -/
theorem ParamsCorrespond.isEdge_jointHarmonic [Nonempty n] [Nonempty n']
    (h_corr : ParamsCorrespond γ γ' l l' s t) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t) :=
  isEdge_of_isJointHarmonic fun w ↦ isJointHarmonic_jointHarmonicAt (h_corr.isMatch w)

end Edge

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open ComplexConjugate Space InnerProductSpace Submodule LinearMap

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

/-- A chosen bilinear map (φ, y) ↦ L_φ y from data and forms of type e on S to forms of type e' on T
that agrees with the theta lift `New.Space.lift` whenever y is of rapid decay and its lift is such a
form. It is built from left inverses of the inclusions of these spaces of functions. -/
def formLift : X →ₗ[ℂ] S.Form e →ₗ[ℂ] T.Form e' :=
  (K.liftBilin.compl₂ (S.rapidFunctions.toSubmodule.subtype.leftInverse ∘ₗ
    (S.formSubmodule e).subtype)).compr₂ (T.formSubmodule e').subtype.leftInverse

/-- The datum φ is an arrow e → e' for the theta kernel K: forms of type e on S are rapid, and their
lifts by φ are forms of type e' on T. -/
def IsArrow (φ : X) : Prop :=
  ∀ y : S.Form e, y.val ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ y)

variable {K e e'}

/-- Complex conjugation F ↦ conj(F), as a conjugate-linear map from forms of type e to forms of
type e', when e' is the conjugate of e. -/
def conjForm {e' : GInf E s → ℂ} (h : e' = star e) : S.Form e →ₗ⋆[ℂ] S.Form e' :=
  (starLinearEquiv ℂ).toLinearMap.restrict fun F hF ↦ by
    subst h
    exact hF.conj

/-- `conjForm h y` is the pointwise complex conjugate of `y`. -/
@[simp]
lemma coe_conjForm {e' : GInf E s → ℂ} (he' : e' = star e) (y : S.Form e) :
    (conjForm he' y : S.Form e') = fun g : G E s ↦ conj (y g) := rfl

/-- Let Φ be an edge e → e' for the real Weil representation `realPairWeil γ γ'`. This means Φ is a
half edge from e to e', and also, with the two groups exchanged, from ē' to ē. A half edge requires
that e is a cusp kernel of order 0, that ∫⟨Φ, Ω(x,1)Φ⟩·conj e(x)/e(1) dx ≠ 0, and that lifts with Φ
of forms of type e are of type e' once they have a level. Let a, b be automorphic characters of
weights γ, γ' with tame parts ψ, ψ', and let f lie in the finite part of the data space of
`S.hom T`. Then for the theta kernel `pairThetaKer S T a b`, the datum
Φ ⊗ f = `integrated (S.hom T) Φ f` is an arrow e → e' (forms of type e are rapid and lift to forms
of type e'), and for the swapped kernel it is an arrow ē' → ē. -/
lemma IsEdge.isArrow [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) :
    IsArrow (pairThetaKer S T a b) e e' (integrated (S.hom T) Φ f) ∧
      IsArrow (pairThetaKer S T a b).swap (star e') (star e) (integrated (S.hom T) Φ f) := by
  -- `f`, hence the datum, is fixed by a level `U × U'`, and real points act on the real vector
  -- only. Under these two conditions `IsHalfEdge.isForm_lift` says that the lift is a form.
  obtain ⟨U, U', h_fix⟩ : ∃ (U : OpenSubgroup (Gf E n)) (U' : OpenSubgroup (Gf E n')),
      ∀ k ∈ U, ∀ k' ∈ U', pairWeil S T a b ((1, k), 1, k') f = f := exists_level_pairWeil a b hf
  let Θ : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T a b
  have h_real : Θ.HasRealPart (realPairWeil γ γ') := pairWeil_integrated S T a b
  have h_real_swap : Θ.swap.HasRealPart (realPairWeil γ γ' ·.swap) := by
    simp [Θ, ThetaKernel.HasRealPart, pairWeil_integrated]
  have h_level (y : G E s → ℂ) : HasLevel (lift Θ (integrated (S.hom T) Φ f) y) U' := by
    simp +contextual [Θ, h_fix, lift_mul_right, ← Prod.mk_one_one]
  have h_level_swap (y : G E t → ℂ) : HasLevel (lift Θ.swap (integrated (S.hom T) Φ f) y) U := by
    simp +contextual [Θ, h_fix, lift_mul_right, ← Prod.mk_one_one]
  constructor
  · exact fun y ↦ ⟨y.prop.mem_rapidFunctions hΦ.isCuspKernel_source,
      hΦ.isForm_lift Θ h_real y.prop U' (h_level y)⟩
  · exact fun y ↦ ⟨y.prop.mem_rapidFunctions hΦ.swapped.isCuspKernel_source,
      hΦ.swapped.isForm_lift Θ.swap h_real_swap y.prop U (h_level_swap y)⟩

/-- Let Φ be an edge e → e' for `realPairWeil γ γ'`. This means Φ is a half edge from e to e', and
also, with the two groups exchanged, from ē' to ē. A half edge requires that e is a cusp kernel of
order 0, that ∫⟨Φ, Ω(x,1)Φ⟩·conj e(x)/e(1) dx ≠ 0, and that lifts with Φ of forms of type e are of
type e' once they have a level. Let a, b be automorphic characters of weights γ, γ' with tame parts
ψ, ψ', and let f lie in the finite part of `S.hom T`. Then for every form y' of type e' on T, the
descent by Φ ⊗ f is a form of type e on S. Here the descent is the conjugate of the lift of ȳ' by
Φ ⊗ f for the swapped kernel of `pairThetaKer S T a b`. -/
lemma IsEdge.isForm_star_lift_swap [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) (y' : T.Form e') :
    S.IsForm e
      (star (lift (pairThetaKer S T a b).swap (integrated (S.hom T) Φ f) (star y'.val))) := by
  have h_swap : IsArrow (pairThetaKer S T a b).swap (star e') (star e) (integrated (S.hom T) Φ f) :=
    (hΦ.isArrow a b hf).right
  have h_conj : S.IsForm (star (star e))
      (star (lift (pairThetaKer S T a b).swap (integrated (S.hom T) Φ f) (star y'.val))) :=
    (h_swap (conjForm rfl y')).right.conj
  rwa [star_star] at h_conj

open MvPolynomial NumberField CompactlySupported in
/-- Let Φ be an edge e → e' for the real Weil representation of weights γ, γ'; that is, Φ is a half
edge e → e', and also conj e' → conj e with the groups exchanged. There is a linear form κ on
polynomials with the following property for all spaces S, T of signs s, t, all characters a, b of
these weights, all f in the finite part of `S.hom T` (spanned by the finite Heisenberg translates of
the vacuum), all polynomials P and all forms y, y' of types e, e'. With the theta kernel
`pairThetaKer S T a b`, the Petersson product of y' with the lift of y by v_P ⊗ f is κ(P) times that
with the lift by Φ ⊗ f, and likewise for the product of ȳ with the transposed lift of ȳ'. Here v_P
is the Fock vector of P, v ⊗ f is `integrated (S.hom T) v f`, the transposed lift is the lift for
`K.swap`, and ȳ is the complex conjugate of y. -/
lemma IsEdge.exists_petersson_lift_eq_mul [WeilData E] {γ γ' : InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))} (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) :
    ∃ κ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ,
      ∀ {S : Space E n s} {T : Space E n' t} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
        (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ'] {f : 𝒮 (S.hom T)},
        f ∈ (S.hom T).finitePart →
        ∀ (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (y : S.Form e) (y' : T.Form e'),
        let K : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T a b
        let φ : 𝒮 (S.hom T) :=
          integrated (S.hom T) (Fock.polyVector (realSigns E (homSigns s t)) P) f
        let φ₀ : 𝒮 (S.hom T) := integrated (S.hom T) Φ f
        T.petersson y' (lift K φ y) = κ P * T.petersson y' (lift K φ₀ y) ∧
        S.petersson (star y.val) (lift K.swap φ (star y'.val)) =
          κ P * S.petersson (star y.val) (lift K.swap φ₀ (star y'.val)) := by
  -- The lift by a monomial `m` is the convolution of the form `lift K φ₀ y` with a continuous
  -- function `α m` of compact support. As `y'` and that form have type `e'`, this scales their
  -- product by a number `c m`. Extend these numbers linearly.
  have he' : IsCuspKernel 0 e' := by simpa using hΦ.swapped.isCuspKernel_source.star
  have h_conv (m : InfinitePlace E × n' × n →₀ ℕ) : ∃ α : C_c(GInf E t, ℂ),
      ∀ {V : Space E (n' × n) (homSigns s t)} {S : Space E n s} {T : Space E n' t} {y : G E s → ℂ}
        {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T), Θ.HasRealPart (realPairWeil γ γ') → S.IsForm e y →
        lift Θ (integrated V (Fock.polyVector (realSigns E (homSigns s t)) (monomial m 1)) f) y =
          realConv α (lift Θ (integrated V Φ f) y) :=
    hΦ.exists_lift_eq_realConv _ ⟨monomial m 1, rfl⟩
  choose α hα using h_conv
  let c (m : InfinitePlace E × n' × n →₀ ℕ) : ℂ := ∫ x : GInf E t, α m x * (conj (e' x) / e' 1)
  let κ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ := (basisMonomials _ ℂ).constr ℂ c
  refine ⟨κ, fun {S T ψ ψ'} a b _ _ f hf P y y' ↦ ?_⟩
  intro K φ φ₀
  obtain ⟨hy, h_form⟩ : y.val ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ₀ y) :=
    (hΦ.isArrow a b hf).left y
  have hy' : y'.val ∈ T.rapidFunctions := y'.prop.mem_rapidFunctions he'
  let L : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ :=
    (K.isLinearMap_petersson_lift hy hy').mk' _ ∘ₗ ((integrated (S.hom T)).flip f).toLinearMap ∘ₗ
      Fock.polyVector _
  have h_L (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
      L Q = T.petersson y' (lift K (integrated (S.hom T) (Fock.polyVector _ Q) f) y) := rfl
  have h_monomial (m : InfinitePlace E × n' × n →₀ ℕ) :
      L (monomial m 1) = c m * T.petersson y' (lift K φ₀ y) := by
    -- convolve with `α m`, then move the real translation to `y'`
    rw [h_L, hα m K (pairWeil_integrated S T a b) y.prop, petersson_realConv_right
      h_form.isBoundedMeasurable (α m).integrable y'.prop.isBoundedMeasurable]
    simp only [c, ← MeasureTheory.integral_mul_const, y'.prop.petersson_real_translate he' h_form,
      mul_assoc]
  have h_eq : L = κ.smulRight (T.petersson y' (lift K φ₀ y)) := (basisMonomials _ ℂ).ext fun m ↦ by
    rw [smulRight_apply, Module.Basis.constr_basis, coe_basisMonomials, h_monomial, smul_eq_mul]
  have h_lift : T.petersson y' (lift K φ y) = κ P * T.petersson y' (lift K φ₀ y) := by
    rw [← h_L, h_eq, LinearMap.smulRight_apply, smul_eq_mul]
  -- Lift and transposed lift give the same integral.
  have h_transpose (χ : 𝒮 (S.hom T)) :
      S.petersson (star y.val) (lift K.swap χ (star y'.val)) = T.petersson y' (lift K χ y) := by
    simpa only [petersson, starRingEnd_apply, Pi.star_apply, star_star] using
      (K.integral_mul_lift_eq_integral_mul_lift_swap hy (star_mem_rapidFunctions hy')).symm
  exact ⟨h_lift, by rw [h_transpose, h_transpose, h_lift]⟩

namespace IsArrow

/-- If some datum φ is an arrow e → e', then for any datum φ' a form z of type e' whose underlying
function is the lift of y by φ' is the value of `New.formLift` at φ' and y. -/
lemma eq_formLift_of_coe_eq (hφ : IsArrow K e e' φ) {y : S.Form e} (z : T.Form e')
    (hz : z.val = lift K φ' y.val) : z = formLift K e e' φ' y := by
  -- Each of the two left inverses in `formLift` undoes the inclusion of its submodule: `y` is
  -- rapid, and `z` is a form of type `e'`.
  let R : Submodule ℂ (G E s → ℂ) := S.rapidFunctions.toSubmodule
  have h_rapid : R.subtype.leftInverse y.val = ⟨y.val, (hφ y).left⟩ :=
    leftInverse_apply_of_inj (ker_subtype R) ⟨y.val, (hφ y).left⟩
  have h_lift : z.val = K.liftBilin φ' (R.subtype.leftInverse y.val) := by rwa [h_rapid]
  exact (leftInverse_apply_of_inj (ker_subtype _) z).symm.trans (congrArg _ h_lift)

attribute [irreducible] formLift

/-- If the datum φ is an arrow from type e to type e' (forms of type e are rapid and lift to forms
of type e'), then the function underlying `formLift K e e' φ y` is the theta lift of y by φ. -/
lemma coe_formLift (hφ : IsArrow K e e' φ) (y : S.Form e) : formLift K e e' φ y = lift K φ y :=
  congrArg Subtype.val (hφ.eq_formLift_of_coe_eq ⟨lift K φ y, (hφ y).right⟩ rfl).symm

/-- If φ is an arrow e → e', then for k, k' in the finite groups of S, T and a form y of type e,
the right translate by k' of the lift of y by φ is the lift by ω(k, k')φ of the right translate of
y by k. -/
lemma formRep_formLift (hφ : IsArrow K e e' φ) (k : Gf E n) (k' : Gf E n') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) =
      formLift K e e' (K.ω ((1, k), 1, k') φ) (S.formRep e k y) := by
  refine hφ.eq_formLift_of_coe_eq _ (funext fun g ↦ ?_)
  rw [formRep_apply, hφ.coe_formLift]
  exact K.lift_equivariant y.prop.toIsAutomorphic φ (1, k) (1, k') g

/-- Let φ be an arrow and k, k' finite points with ω(k, k')φ = cφ'. Then the translate by k' of
the lift of a form y by φ is c times the lift by φ' of the translate of y by k. -/
lemma formRep_formLift_of_eq_smul (hφ : IsArrow K e e' φ) {k : Gf E n} {k' : Gf E n'} {c : ℂ}
    (hω : K.ω ((1, k), 1, k') φ = c • φ') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) = c • formLift K e e' φ' (S.formRep e k y) := by
  simp [hφ.formRep_formLift k, hω]

/-- If φ is an arrow e → e' and, for the swapped kernel, an arrow ε' → ε, then
∫_{[T]} z·L_φ y = ∫_{[S]} y·Lᵗ_φ z for forms y of type e and z of type ε', where L_φ is the lift and
Lᵗ_φ the transposed lift by φ. -/
lemma integral_mul_formLift_swap (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (y : S.Form e) (z : T.Form ε') :
    ∫ g : G E t, z g * formLift K e e' φ y g ∂T.quotMeasure =
      ∫ g : G E s, y g * formLift K.swap ε' ε φ z g ∂S.quotMeasure := by
  simpa only [hφ.coe_formLift, h_swap.coe_formLift] using
    K.integral_mul_lift_eq_integral_mul_lift_swap (hφ y).left (h_swap z).left

/-- If φ is an arrow e → e' and, for the swapped kernel, an arrow between the conjugate types, then
⟨L_φ y, x⟩ = ⟨y, conj(Lᵗ_φ conj(x))⟩, where L_φ is the lift and Lᵗ_φ the transposed lift by φ. So
the adjoint of the lift is the descent x ↦ conj(Lᵗ_φ conj(x)). -/
lemma inner_formLift_adjoint (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (hε' : ε' = star e') (he : e = star ε) (x : T.Form e')
    (y : S.Form e) :
    ⟪formLift K e e' φ y, x⟫_ℂ = ⟪y, conjForm he (formLift K.swap ε' ε φ (conjForm hε' x))⟫_ℂ := by
  have hx_conj : star x.val ∈ T.rapidFunctions := (h_swap (conjForm hε' x)).left
  have h_descent : (conjForm he (formLift K.swap ε' ε φ (conjForm hε' x))).val =
      star (lift K.swap φ (star x.val)) := congrArg star (h_swap.coe_formLift (conjForm hε' x))
  rw [inner_eq_petersson, inner_eq_petersson, hφ.coe_formLift, h_descent, ← conj_petersson,
    K.petersson_lift_eq_petersson_descent (hφ y).left
      (by simpa using star_mem_rapidFunctions hx_conj), conj_petersson]

end IsArrow

end Arrow

end New

end

end GrhPort2

-- Lib.Weil.Unramified.HeckeTransfer
section GrhPort3

/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-- The complex number χ(ϖ_w)·q_w^{N/2}, where N is the cardinality of n,
χ = `New.AutChar.spaceChar` a N is the Hecke character x ↦ a(x/x̄)υ(x)^{−N} and ϖ_w the chosen
uniformiser at w. -/
noncomputable def New.AutChar.frobValue {E : Type} [Field E] [CMType E] [WeilData E] (a : AutChar E)
    (n : Type*) [Fintype n] (w : FinPlace E) : ℂ :=
  (a.spaceChar (Fintype.card n)).atUniformizer w * √w.q ^ Fintype.card n

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt
open Finset hiding card

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

lemma FinPlace.coe_q_eq_sq_sqrt : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp

/-- A Hecke character unramified at w takes at x ∈ E_w^× the value χ(ϖ_w)^(ord_w x). -/
lemma CharUnramifiedAt.apply_locFullIdele {χ : HeckeChar E} (h : CharUnramifiedAt (finPart χ) w)
    (x : (LocField w)ˣ) :
    χ.val (locFullIdele w x) = χ.atUniformizer w ^ (-(v x.val).log) := by
  -- Both sides are values of the finite part of `χ` at ideles concentrated at `w`.
  have h_locIdele : unitsMapNonUnital (singleAdele w) x = locIdele w x := rfl
  simpa [HeckeChar.atUniformizer, HeckeChar.finPart, locFullIdele, h_locIdele]
    using congrArg Units.val (h.apply_locIdele_eq_zpow x)

omit [DecidableEq n] in
/-- If the `i`-th term is the sum of `y U` over the subspaces `U` of 𝔽_w^n of dimension `i`, then
the sum `New.heckePolyEval` is the sum of `heckePolyCoeff X U • y U` over all subspaces. -/
lemma heckePolyEval_sum_finrank_eq (y : Submodule (ResField w) (n → ResField w) → W) (X : ℂ) :
    heckePolyEval n w (fun i : ℕ ↦ ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) |
        Module.finrank (ResField w) U = i}, y U) X =
      ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff X U • y U := by
  have h_dim (U : Submodule (ResField w) (n → ResField w)) :
      Module.finrank (ResField w) U ∈ range (card n + 1) :=
    mem_range_succ_iff.mpr (U.finrank_le.trans_eq (Module.finrank_pi _))
  rw [← sum_fiberwise_of_maps_to fun U _ ↦ h_dim U, heckePolyEval]
  simp only [smul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun U hU ↦ ?_
  rw [heckePolyCoeff, (mem_filter.mp hU).right, card_ResField]

/-- On K_w-fixed vectors the Hecke polynomials at a split place w and at its conjugate are sums over
the subspaces U of 𝔽_w^n, with coefficients `New.heckePolyCoeff` and coset representatives the
transpose, respectively the inverse, of γ_U = `New.basicCosetRep U`. -/
lemma heckePolyOp_eq_sum (hw : w.IsSplit) {v : W} (hv : v ∈ sphericalAt π w) (X : ℂ) :
    heckePolyOp π hw X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v ∧
    heckePolyOp π hw.star X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (basicCosetRep U)⁻¹) v := by
  have hv_level : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  -- The operators `T_{w,i}` and `T_{w̄,i}` are sums over the subspaces `U` of dimension `i`.
  have h_at (i : ℕ) : heckeSplit π hw i v =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | Module.finrank (ResField w) U = i},
        π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v :=
    heckeGL_eq_sum hv_level
  have h_at_star (i : ℕ) : heckeSplit π hw.star i v =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | Module.finrank (ResField w) U = i},
        π (ofSplitPlace hw (basicCosetRep U)⁻¹) v :=
    (heckeSplit_star hw i hv).trans (heckeFun_basicDoubleCoset_inv hv_level)
  simp only [← heckePolyEval_sum_finrank_eq]
  simp [heckePolyOp, heckePolyEval, h_at, h_at_star]

@[simp]
lemma HeckeChar.norm_atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ‖χ.atUniformizer w‖ = 1 :=
  Circle.norm_coe _

/-- If the base change of a is unramified at the split place w, then a ∘ det is trivial on K_w. -/
lemma CharUnramifiedAt.det_maxCompactAt_eq_one (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hw : w.IsSplit) {g : Gf E n} {s : n → ℤˣ} (hg : g ∈ maxCompactAt n w) :
    a.val (detFin s g) = 1 := by
  obtain ⟨hg_Kf, hg_supp⟩ : g ∈ stdLevel E n ∧ g ∈ Gf.supportedOn n {w} := Subgroup.mem_inf.mp hg
  ext
  rw [detFin_of_mem_supportedOn, detOn_eq_prod, prod_singleton,
    ← AutChar.baseChange_apply_coe_toFun,
    ha.apply_locFullIdele]
  · -- The determinant of `g` at `w` is a unit, as `g` lies in `stdLevel`.
    simp [mem_intGL_iff_det.mp (mem_stdLevel_iff.mp hg_Kf w)]
  · simp [hw]
  · simpa using hg_supp

namespace SiegelWeil

/-! ### The Hecke polynomials on the vacuum -/

/-- The product of `1 - q ^ j * X` over `j < k + l` splits into the first `k` factors and the
product of length `l` at `q ^ k * X`. -/
lemma qPochhammer_add (q k l : ℕ) (X : ℂ) :
    qPochhammer q (k + l) X = qPochhammer q k X * qPochhammer q l ((q : ℂ) ^ k * X) := by
  simp only [qPochhammer, prod_range_add, pow_add, mul_assoc, mul_left_comm ((q : ℂ) ^ k)]

open Classical in
/-- The `q`-binomial theorem weighted by integrality at `w`. Let `y` be a matrix over `E_w` with
columns indexed by `ι₂`, `c : ℂ`, and `γ_U = basicCosetRep U`. The sum over the subspaces `U` of
`𝔽_w^ι₂` of `heckePolyCoeff X U * c ^ dim U` times the indicator that `y γ_U⁻¹` is integral is
`qPochhammer q (card ι₂ - r) (X * c)` times the indicator that `y` is integral, where `r` is the
rank of `y` modulo `w`. -/
private lemma sum_heckePolyCoeff_mul_ite_integral_eq {ι₁ ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (X c : ℂ) (y : Matrix ι₁ ι₂ (LocField w)) :
    ∑ U : Submodule (ResField w) (ι₂ → ResField w),
        heckePolyCoeff X U * (c ^ Module.finrank (ResField w) U *
          if ∀ (i : ι₁) (j : ι₂), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1 then 1 else 0) =
      qPochhammer w.q (card ι₂ - (y.map residueOrZero).rank) (X * c) *
        if ∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1 then 1 else 0 := by
  -- Only the subspaces `U` of the kernel of `y` modulo `w` contribute, and only for integral `y`.
  have h_integral (U : Submodule (ResField w) (ι₂ → ResField w)) :
      (∀ (i : ι₁) (j : ι₂), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1) ↔
        (∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1) ∧ U ≤ residueKer y := by
    rw [v_mul_inv_le_one_iff (basicCosetRep_mem_and_residueKer_eq U).left,
      (basicCosetRep_mem_and_residueKer_eq U).right]
  have h_coeff (U : Submodule (ResField w) (ι₂ → ResField w)) :
      heckePolyCoeff X U * c ^ Module.finrank (ResField w) U = heckePolyCoeff (X * c) U := by
    simp only [heckePolyCoeff, ← neg_mul, mul_pow, mul_right_comm]
  have h_binom : ∑ U : Submodule (ResField w) (ι₂ → ResField w) with U ≤ residueKer y,
      heckePolyCoeff (X * c) U =
        qPochhammer w.q (card ι₂ - (y.map residueOrZero).rank) (X * c) := by
    rw [q_binomial_submodule, card_ResField, card_sub_rank_eq_finrank_ker]
  simp only [h_integral, ← mul_assoc, h_coeff]
  by_cases hy : ∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1
  · simp only [← h_binom, sum_filter, ite_eq_left hy, and_iff_right hy, mul_one, mul_boole]
  · simp [hy]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- An adelic matrix lies in the box of vectors integral at w if and only if its component at w has
integral entries. -/
lemma matrixToVec_mem_integralBox_singleton (y : Matrix m n (𝔸f E)) :
    matrixToVec y ∈ integralBox (m × n) {w} ↔ ∀ (i : m) (j : n), v (y.map (evalAt w) i j) ≤ 1 := by
  simp [mem_integralBox, idem_mul_mem_Ô, matrixToVec, evalAt_apply]

variable [WeilData E]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {f : 𝒮 (S.hom T)} {p : ℂ → ℂ}

omit [DecidableEq n] in
/-- Let the base change of a be unramified at w, let χ = `a.spaceChar N` with N the cardinality of
n, and let x ∈ E_w^× have order i. Then χ(x)·|x|^(−N/2) = z^i with z = `a.frobValue n w`. -/
lemma spaceChar_div_sqrt_ideleAbs_pow (ha : CharUnramifiedAt a.baseChange.finPart w)
    {x : (LocField w)ˣ} {i : ℕ} (hx : v x.val = WithZero.exp (-(i : ℤ))) :
    (a.spaceChar (card n)).val (locFullIdele w x) / (√(ideleAbs (locFullIdele w x)) : ℂ) ^ card n =
      a.frobValue n w ^ i := by
  have h_char : (a.spaceChar (card n)).val (locFullIdele w x) =
      (a.spaceChar (card n)).atUniformizer w ^ i := by
    simp [AutChar.spaceChar, ha.apply_locFullIdele, (charUnramifiedAt_upsilon w).apply_locFullIdele,
      hx, atUniformizer, mul_pow, pow_right_comm]
  have h_abs : √(ideleAbs (locFullIdele w x)) = (√w.q ^ i)⁻¹ := by
    simp [ideleAbs_locFullIdele, norm_locField_eq_q_zpow, hx, Real.sqrt_eq_rpow,
      ← Real.rpow_pow_comm, Real.inv_rpow]
  simp [h_char, h_abs, frobValue, mul_pow, pow_right_comm]

/-- Translates of the vacuum by the group of T. Let w be split, the base change of a unramified at
w, and f a vacuum at w. Let U be a subspace of 𝔽_w^m of dimension i and γ_U = `New.basicCosetRep U`.
Then γ_Uᵀ sends f to `schrodingerOp {w} Ψ f` (`New.Space.schrodingerOp`), where Ψ is the function
x ↦ z^i·𝟙(xᵀγ_U⁻¹) on finite adelic matrices, read at w. Here 𝟙 is the indicator of the integral
matrices over E_w and z = `a.frobValue n w`. -/
lemma pairWeil_transposeGL_basicCosetRep (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    (U : Submodule (ResField w) (m → ResField w)) :
    pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      (S.hom T).schrodingerOp {w}
        (fun x : m × n → 𝔸f E ↦ a.frobValue n w ^ Module.finrank (ResField w) U *
          if ∀ (i : n) (j : m),
            v ((((vecToMatrix x).map (evalAt w))ᵀ * (basicCosetRep U)⁻¹.val) i j) ≤ 1
          then 1 else 0) f := by
  classical
  set γ : GL m (LocField w) := basicCosetRep U
  obtain ⟨⟨-, -, hγ_det : v γ.det.val = WithZero.exp (-(Module.finrank (ResField w) U : ℤ))⟩, -⟩ :=
    basicCosetRep_mem_and_residueKer_eq U
  have h_det : v (transposeGL γ).det.val = WithZero.exp (-(Module.finrank (ResField w) U : ℤ)) := by
    simpa using hγ_det
  have h_local : (ofSplitPlace hw (transposeGL γ))⁻¹.val.val.map (evalAt w) = γ⁻¹.valᵀ := by
    rw [← map_inv]
    exact congrArg Units.val (atPlace_ofSplitPlace hw (transposeGL γ)⁻¹)
  have h_integral (x : m × n → 𝔸f E) :
      matrixToVec ((ofSplitPlace hw (transposeGL γ))⁻¹.val.val * vecToMatrix x) ∈
          integralBox (m × n) {w} ↔
        ∀ (i : n) (j : m), v ((((vecToMatrix x).map (evalAt w))ᵀ * γ⁻¹.val) i j) ≤ 1 := by
    rw [matrixToVec_mem_integralBox_singleton, Matrix.map_mul, h_local, forall_comm,
      ← transpose_transpose (_ * _), transpose_mul, transpose_transpose]
    rfl
  -- Write `f` as `schrodingerOp {w} Ψ f` with `Ψ` the indicator of the matrices integral at `w`;
  -- `pairWeil_schrodingerOp_of_mem_supportedOn` moves `Ψ`, with a scalar that depends on `det γ`.
  nth_rw 1 [← hf]
  simp (disch := simp [hw]) only [← schrodingerOp_boxIndicator, ← coe_singleton, detOn_eq_prod,
    pairWeil_schrodingerOp_of_mem_supportedOn, smul_schrodingerOp]
  congr 2 with x
  simp only [← h_integral, ← spaceChar_div_sqrt_ideleAbs_pow ha h_det]
  simp [boxIndicator]

/-- Translates of the vacuum by the group of S. Let w be split, the base change of b unramified at
w, and f a vacuum at w. Let U be a subspace of 𝔽_w^n of dimension i and γ_U = `New.basicCosetRep U`.
Then γ_U⁻¹ sends f to `schrodingerOp {w} Ψ f` (`New.Space.schrodingerOp`), where Ψ is the function
x ↦ z^i·𝟙(xγ_U⁻¹) on finite adelic matrices, read at w. Here 𝟙 is the indicator of the integral
matrices over E_w and z = `b.frobValue m w`. -/
lemma pairWeil_basicCosetRep_inv (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    (U : Submodule (ResField w) (n → ResField w)) :
    pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      (S.hom T).schrodingerOp {w}
        (fun x : m × n → 𝔸f E ↦ b.frobValue m w ^ Module.finrank (ResField w) U *
          if ∀ (i : m) (j : n),
            v (((vecToMatrix x).map (evalAt w) * (basicCosetRep U)⁻¹.val) i j) ≤ 1
          then 1 else 0) f := by
  classical
  set γ : GL n (LocField w) := basicCosetRep U
  obtain ⟨⟨-, -, hγ_det : v γ.det.val = WithZero.exp (-(Module.finrank (ResField w) U : ℤ))⟩, -⟩ :=
    basicCosetRep_mem_and_residueKer_eq U
  have h_local : (ofSplitPlace hw γ⁻¹).val.val.map (evalAt w) = γ⁻¹.val :=
    congrArg Units.val (atPlace_ofSplitPlace hw γ⁻¹)
  have h_integral (x : m × n → 𝔸f E) :
      matrixToVec (vecToMatrix x * (ofSplitPlace hw γ⁻¹).val.val) ∈ integralBox (m × n) {w} ↔
        ∀ (i : m) (j : n), v (((vecToMatrix x).map (evalAt w) * γ⁻¹.val) i j) ≤ 1 := by
    rw [matrixToVec_mem_integralBox_singleton, Matrix.map_mul, h_local]
  -- Write `f` as `schrodingerOp {w} Ψ f` with `Ψ` the indicator of the matrices integral at `w`;
  -- `pairWeil_schrodingerOp_of_mem_supportedOn` moves `Ψ`, with a scalar that depends on `det γ`.
  nth_rw 1 [← hf]
  simp (disch := simp [hw]) only [← schrodingerOp_boxIndicator, ← coe_singleton, detOn_eq_prod,
    pairWeil_schrodingerOp_of_mem_supportedOn, smul_schrodingerOp]
  congr 2 with x
  simp only [← h_integral, ← spaceChar_div_sqrt_ideleAbs_pow hb hγ_det]
  simp [boxIndicator, div_eq_mul_inv]

/-- Let w be split of norm q, let the base changes of a and b be unramified at w, and let f be a
vacuum at w (fixed by `projOn {w}`). Let γ_U = `basicCosetRep U`, the representative, with kernel U
mod w, of a coset in the double coset of diag(ϖ1_j, 1), where j = dim U. Let `segmentDatum d c` be
`schrodingerOp {w} Ψ f` (`New.Space.schrodingerOp`), where Ψ(x) is ∏_{l<r}(1 − q^l cX) with
r = d − rank(x mod w) if the matrix x is integral at w, and 0 otherwise. Then the sum over the
subspaces U of 𝔽_w^m of `heckePolyCoeff X U` = (−X)^j q^(j choose 2) times the `pairWeil` action of
γ_Uᵀ at w in the group of T sends f to `segmentDatum d c` with d = `card m` and
c = `a.frobValue n w` = χ(ϖ_w)q^{N/2}, where N = `card n` and χ is x ↦ a(x/x̄)υ(x)^{−N}.

The same holds in the group of S with the subspaces of 𝔽_w^n, with γ_U⁻¹, d = `card n` and
c = `b.frobValue m w`. -/
lemma sum_heckePolyCoeff_smul_pairWeil
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    let segmentDatum (d : ℕ) (c : ℂ) : 𝒮 (S.hom T) :=
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (d - (x ()).rank) (X * c)) f
    ∑ U : Submodule (ResField w) (m → ResField w),
        heckePolyCoeff X U •
          pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      segmentDatum (card m) (a.frobValue n w) ∧
    ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      segmentDatum (card n) (b.frobValue m w) := by
  -- Read an adelic matrix `x` at `w`. The translates of `f` are given by
  -- `pairWeil_transposeGL_basicCosetRep` and `pairWeil_basicCosetRep_inv`; summing them over the
  -- subspaces `U` is the `q`-binomial theorem, for the matrix `loc x` or its transpose.
  let loc (x : m × n → 𝔸f E) : Matrix m n (LocField w) := (vecToMatrix x).map (evalAt w)
  -- `y * (basicCosetRep U)⁻¹` is integral if and only if `y` is integral and `U` lies in the kernel
  -- of `y` modulo `w`; the dimension of that kernel is the width of `y` minus its rank.
  have h_binom {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
      (y : Matrix I J (LocField w)) (c : ℂ) :
      ∑ U : Submodule (ResField w) (J → ResField w),
          heckePolyCoeff X U * (c ^ Module.finrank (ResField w) U *
            if ∀ (i : I) (j : J), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1 then 1 else 0) =
        if ∀ (i : I) (j : J), v (y i j) ≤ 1 then
          qPochhammer w.q (card J - (y.map residueOrZero).rank) (X * c) else 0 := by
    rw [← mul_boole]
    convert sum_heckePolyCoeff_mul_ite_integral_eq X c y
  have h_dat (d : ℕ) (c : ℂ) :
      residueDatum (fun () ↦ w) (fun x ↦ qPochhammer w.q (d - (x ()).rank) (X * c)) =
        fun x ↦ if ∀ (i : m) (j : n), v (loc x i j) ≤ 1 then
          qPochhammer w.q (d - ((loc x).map residueOrZero).rank) (X * c) else 0 := by
    ext x
    simp [residueDatum, loc, vecToMatrix, ← evalAt_apply, mem_LocInt]
  simp only [pairWeil_transposeGL_basicCosetRep ha hw hf, pairWeil_basicCosetRep_inv hb hw hf,
    h_dat, smul_schrodingerOp, ← _root_.sum_apply, ← map_sum]
  constructor
  · congr with x
    simpa [loc, transpose_map, forall_comm (α := n)] using h_binom (loc x)ᵀ (a.frobValue n w)
  · congr with x
    simpa [loc] using h_binom (loc x) (b.frobValue m w)

/-- The local identity behind the transfer, in the group of T. Let w be split of norm q, let the
base changes of a and b be unramified at w, and let f be a vacuum at w. Write
γ_U = `New.basicCosetRep U`. The sum over the subspaces U of 𝔽_w^m of `heckePolyCoeff X U` times
the action of γ_Uᵀ sends f to `schrodingerOp {w} Ψ f` (`New.Space.schrodingerOp`). Here Ψ(x) is
∏_{l<r}(1 − q^l X α) if the matrix x is integral at w, and 0 otherwise, where α = `a.frobValue n w`
and r is `card m` minus the rank of x modulo w. -/
lemma sum_heckePolyCoeff_smul_pairWeil_transposeGL
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    ∑ U : Submodule (ResField w) (m → ResField w),
        heckePolyCoeff X U •
          pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (card m - (x ()).rank) (X * a.frobValue n w))
        f :=
  (sum_heckePolyCoeff_smul_pairWeil ha hb hw hf X).left

/-- The local identity behind the transfer, in the group of S. Let w be split of norm q, let the
base changes of a and b be unramified at w, and let f be a vacuum at w. Write
γ_U = `New.basicCosetRep U`. The sum over the subspaces U of 𝔽_w^n of `heckePolyCoeff X U` times
the action of γ_U⁻¹ sends f to `schrodingerOp {w} Ψ f` (`New.Space.schrodingerOp`). Here Ψ(x) is
∏_{l<r}(1 − q^l X β) if the matrix x is integral at w, and 0 otherwise, where β = `b.frobValue m w`
and r is `card n` minus the rank of x modulo w. -/
lemma sum_heckePolyCoeff_smul_pairWeil_inv
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (card n - (x ()).rank) (X * b.frobValue m w))
        f :=
  (sum_heckePolyCoeff_smul_pairWeil ha hb hw hf X).right

/-- The Weil representation `New.pairWeil S T a b` restricted to the finite adelic points of the
unitary group of S. -/
noncomputable def pairWeilSource (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E n) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inl (G E s) (G E t)).comp (MonoidHom.inr (GInf E s) (Gf E n))

/-- The Weil representation `New.pairWeil S T a b` restricted to the finite adelic points of the
unitary group of T. -/
noncomputable def pairWeilTarget (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E m) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inr (G E s) (G E t)).comp (MonoidHom.inr (GInf E t) (Gf E m))

lemma pairWeilSource_apply (g : Gf E n) :
    pairWeilSource S T a b g f = pairWeil S T a b ((1, g), 1, 1) f :=
  rfl

lemma pairWeilTarget_apply (h : Gf E m) :
    pairWeilTarget S T a b h f = pairWeil S T a b ((1, 1), 1, h) f :=
  rfl

/-- Let S and T be hermitian spaces of ranks n and m = n + k, and let a, b be automorphic characters
whose base changes are unramified at the split place w of norm q. Let f in 𝒮(Hom(S, T)) be fixed by
`projOn {w}`. Then f is spherical at w for the Weil action `New.pairWeil` S T a b, (g, h) ↦ a(det h)
b(det g)⁻¹ ω(x ↦ hxg⁻¹), restricted to the finite unitary groups of T (`pairWeilTarget`) and of S
(`pairWeilSource`). Moreover P^T_w(X/α) f = ∏_{l<k}(1 − q^l X) · P^S_{w̄}(q^k X/β) f, where P is the
Hecke polynomial `New.heckePolyOp`, ∑_i (−X)^i q^(i choose 2) T_i, at w (for T) and at w̄ (for S).
Here α = `a.frobValue n w` and β = `b.frobValue m w`, where `c.frobValue N w` = χ(ϖ_w) q^{N/2} with
χ(x) = c(x/x̄) υ(x)^{−N}. -/
lemma heckePolyOp_pairWeilTarget (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) :
    f ∈ sphericalAt (pairWeilSource S T a b) w ∧
    f ∈ sphericalAt (pairWeilTarget S T a b) w ∧
    ∀ X : ℂ,
      heckePolyOp (pairWeilTarget S T a b) hw (X / a.frobValue n w) f =
        qPochhammer w.q k X •
          heckePolyOp (pairWeilSource S T a b) hw.star (w.q ^ k * X / b.frobValue m w) f := by
  -- The maximal compact groups fix the vacuum, as the characters are unramified.
  have ⟨source_sph, target_sph⟩ : f ∈ sphericalAt (pairWeilSource S T a b) w ∧
      f ∈ sphericalAt (pairWeilTarget S T a b) w := by
    simp [pairWeilSource_apply, pairWeilTarget_apply, ha, hb,
      pairWeil_eq_smul_of_projOn_eq {w} hf, det_maxCompactAt_eq_one _ hw]
  refine ⟨source_sph, target_sph, fun X ↦ ?_⟩
  -- By the two local identities both Hecke polynomials send `f` to a datum `N d Y`.
  let N (d : ℕ) (Y : ℂ) : 𝒮 (S.hom T) :=
    schrodingerOp (S.hom T) {w}
      (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
        qPochhammer w.q (d - (x ()).rank) Y) f
  have hT (Y : ℂ) :
      heckePolyOp (pairWeilTarget S T a b) hw Y f = N (card m) (Y * a.frobValue n w) :=
    (heckePolyOp_eq_sum hw target_sph Y).left.trans
      (sum_heckePolyCoeff_smul_pairWeil_transposeGL ha hb hw hf Y)
  have hS (Y : ℂ) :
      heckePolyOp (pairWeilSource S T a b) hw.star Y f = N (card n) (Y * b.frobValue m w) :=
    (heckePolyOp_eq_sum hw source_sph Y).right.trans
      (sum_heckePolyCoeff_smul_pairWeil_inv ha hb hw hf Y)
  -- Modulo `w`, the kernel of `xᵀ` has `k` dimensions more than the kernel of `x`.
  have h_split (x : Matrix m n (ResField w)) :
      qPochhammer w.q (card m - x.rank) X =
        qPochhammer w.q k X * qPochhammer w.q (card n - x.rank) (w.q ^ k * X) := by
    rw [hk, add_comm (card n), Nat.add_sub_assoc x.rank_le_card_width, qPochhammer_add]
  have hq_ne : (√w.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
  have hα_ne : a.frobValue n w ≠ 0 := by
    unfold frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hq_ne)
  have hβ_ne : b.frobValue m w ≠ 0 := by
    unfold frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hq_ne)
  rw [hT, hS, div_mul_cancel₀ X hα_ne, div_mul_cancel₀ (w.q ^ k * X) hβ_ne, smul_schrodingerOp]
  congr! 2
  ext x
  simp only [residueDatum, h_split, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-! ### Transfer through equivariant maps and lifts -/

/-- Hecke transfer through an equivariant map. Let w be split, let S have rank n and T rank
m = n + k, let a and b be unramified at w, and let f be a vacuum at w. Let Λ be linear with
Λ(ω(g,h)f) = π(g)ρ(h)Λf for all finite adelic g, h. Then Λf is K_w-fixed for π and ρ, and
P_w^ρ(X)Λf = ∏_{l<k}(1 − q^l αX)·P_{w̄}^π(q^k αβ⁻¹X)Λf, where P is the Hecke polynomial
`New.heckePolyOp`, q the norm of w, α = `a.frobValue n w` and β = `b.frobValue m w`. -/
lemma hecke_transfer_of_equivariant (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (Λ : 𝒮 (S.hom T) →ₗ[ℂ] W)
    (π : Representation ℂ (Gf E n) W) (ρ : Representation ℂ (Gf E m) W)
    (hΛ : ∀ (g : Gf E n) (h : Gf E m), Λ (pairWeil S T a b ((1, g), 1, h) f) = π g (ρ h (Λ f))) :
    Λ f ∈ sphericalAt π w ∧
    Λ f ∈ sphericalAt ρ w ∧
    ∀ X : ℂ,
      heckePolyOp ρ hw X (Λ f) =
        qPochhammer w.q k (a.frobValue n w * X) •
          heckePolyOp π hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X) (Λ f) := by
  -- Apply `Λ` to the identities of `heckePolyOp_pairWeilTarget` for the vacuum.
  obtain ⟨source_sph, target_sph, h_vacuum⟩ := heckePolyOp_pairWeilTarget hk ha hb hw hf
  have hπ (g : Gf E n) : π g (Λ f) = Λ (pairWeilSource S T a b g f) := by
    simp [pairWeilSource_apply, hΛ]
  have hρ (h : Gf E m) : ρ h (Λ f) = Λ (pairWeilTarget S T a b h f) := by
    simp [pairWeilTarget_apply, hΛ]
  have π_sph : Λ f ∈ sphericalAt π w := fun κ ↦ by rw [hπ, source_sph κ, map_smul]
  have ρ_sph : Λ f ∈ sphericalAt ρ w := fun κ ↦ by rw [hρ, target_sph κ, map_smul]
  refine ⟨π_sph, ρ_sph, fun X ↦ ?_⟩
  have hT (Y : ℂ) :
      heckePolyOp ρ hw Y (Λ f) = Λ (heckePolyOp (pairWeilTarget S T a b) hw Y f) := by
    simp only [heckePolyOp_eq_sum hw ρ_sph, heckePolyOp_eq_sum hw target_sph, hρ, map_sum, map_smul]
  have hS (Y : ℂ) :
      heckePolyOp π hw.star Y (Λ f) = Λ (heckePolyOp (pairWeilSource S T a b) hw.star Y f) := by
    simp only [heckePolyOp_eq_sum hw π_sph, heckePolyOp_eq_sum hw source_sph, hπ, map_sum, map_smul]
  have hq_ne : (√w.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
  have hα_ne : a.frobValue n w ≠ 0 := by
    unfold frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hq_ne)
  rw [hT, hS, ← map_smul, div_mul_eq_mul_div, mul_assoc, ← h_vacuum, mul_div_cancel_left₀ X hα_ne]

/-- Hecke transfer through a pairing. Let w be split of norm q, S of rank n, T of rank m = n + k, a,
b unramified at w, and f a vacuum at w. Let B be bilinear on M × W, where M is a space of data that
contains f, and suppose that for finite g, h the translate ω(g,h)f lies in M and
ρ(h)B(f,v) = B(ω(g,h)f, π(g)v). If v is K_w-fixed, then B(f,v) is K_w-fixed and
P_w^ρ(X) B(f,v) = ∏_{l<k}(1 − q^l αX) · B(f, P_w^π(q^k αβ⁻¹X) v), where P is the Hecke polynomial
`New.heckePolyOp`, α = `a.frobValue n w` and β = `b.frobValue m w` (`New.AutChar.frobValue`). -/
lemma hecke_transfer_of_pairing (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {ρ : Representation ℂ (Gf E m) Z} {M : Submodule ℂ (𝒮 (S.hom T))} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z)
    (hfM : f ∈ M)
    (hB : ∀ (g : Gf E n) (h : Gf E m) (v : W), ∃ Ψ : M,
      Ψ.val = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, hfM⟩ v) = B Ψ (π g v))
    {v : W} (hv : v ∈ sphericalAt π w) :
    B ⟨f, hfM⟩ v ∈ sphericalAt ρ w ∧
    ∀ X : ℂ,
      heckePolyOp ρ hw X (B ⟨f, hfM⟩ v) =
        qPochhammer w.q k (a.frobValue n w * X) •
          B ⟨f, hfM⟩ (heckePolyOp π hw (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v) := by
  -- The Hecke operators of `T` on `B f v`, and those of `S` on `v`, move to the datum `f`, the
  -- latter from `w` to `w̄`; there the identity for the vacuum applies. As `hB` is known only at
  -- `f`, extend `B` to all data and view it as a map into `W →ₗ[ℂ] Z`, on which `π` acts through
  -- the source and `ρ` through the target. By `hB` this map is equivariant at `f`.
  obtain ⟨B, rfl⟩ : ∃ B' : 𝒮 (S.hom T) →ₗ[ℂ] W →ₗ[ℂ] Z, B'.comp M.subtype = B := B.exists_extend
  have h_equiv (g : Gf E n) (h : Gf E m) :
      B (pairWeil S T a b ((1, g), 1, h) f) = π.linHom 1 g (Representation.linHom 1 ρ h (B f)) := by
    -- `hB` at `g`, `h`, with the datum `Ψ` replaced by its value.
    have h_pair (u : W) : ρ h (B f u) = B (pairWeil S T a b ((1, g), 1, h) f) (π g u) := by
      obtain ⟨Ψ, hΨ_val, hΨ_eq⟩ := hB g h u
      simpa [← hΨ_val] using hΨ_eq
    ext u
    simp [h_pair]
  obtain ⟨π_sph, ρ_sph, h_hecke⟩ :
      B f ∈ sphericalAt (π.linHom 1) w ∧ B f ∈ sphericalAt (Representation.linHom 1 ρ) w ∧
        ∀ X : ℂ, heckePolyOp (Representation.linHom 1 ρ) hw X (B f) =
          qPochhammer w.q k (a.frobValue n w * X) •
            heckePolyOp (π.linHom 1) hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X)
              (B f) :=
    hecke_transfer_of_equivariant hk ha hb hw hf B (π.linHom 1) (Representation.linHom 1 ρ) h_equiv
  refine ⟨fun g ↦ LinearMap.congr_fun (ρ_sph g) v, fun X ↦ ?_⟩
  -- The adjoint of the Hecke polynomial of `π` at `w̄` is the one at `w`.
  have h_adjoint (Y : ℂ) :
      heckePolyOp (π.linHom 1) hw.star Y (B f) v = B f (heckePolyOp π hw Y v) :=
    (heckePolyOp_adjoint hw .applyₗ hv π_sph (by simp) Y).symm
  -- Evaluation at `v` commutes with the Hecke polynomial of `ρ`, which acts on the values only.
  calc heckePolyOp ρ hw X (B f v)
      = heckePolyOp (Representation.linHom 1 ρ) hw X (B f) v :=
        (map_heckePolyOp (LinearMap.applyₗ v) X (by simp)).symm
    _ = qPochhammer w.q k (a.frobValue n w * X) •
          B f (heckePolyOp π hw (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v) := by
      rw [h_hecke, LinearMap.smul_apply, h_adjoint]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Hecke transfer through the transposed theta lift, which sends functions on the group of T to
functions on the group of S. Let w be split of norm q, S of rank n, T of rank m = n + k, and a, b
unramified at w̄. Let f be a vacuum at w̄, that is, fixed by the averaging operator `projOn {w̄}`
over integral vectors at w and w̄, and let y be automorphic of rapid decay on the group of T and,
for right translation `finRightRep` by the finite adelic group, K_w-fixed. Then the lift F of y is
K_w-fixed, and the lift of P_w(X) y is ∏_{l<k}(1 − q^l αX) · P_w(q^k αβ⁻¹X) F. Here
P_w(X) = ∑_{i ≤ rank} (−X)^i q^{i choose 2} T_{w,i} is `New.heckePolyOp`,
α = `a.frobValue n (star w)` and β = `b.frobValue m (star w)` (χ(ϖ_{w̄}) q^{N/2} for the Hecke
character χ attached to a, resp. b, in rank N = n, resp. m). -/
lemma lift_swap_heckePolyOp (hk : card m = card n + k) (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hb : CharUnramifiedAt b.baseChange.finPart (star w))
    (hf : (S.hom T).projOn {star w} f = f) {y : G E t → ℂ} (hy_rapid : y ∈ T.rapidFunctions)
    (hy_sph : y ∈ sphericalAt (finRightRep E t) w) :
    lift (pairThetaKer S T a b).swap f y ∈ sphericalAt (finRightRep E s) w ∧
    ∀ X : ℂ,
      lift (pairThetaKer S T a b).swap f (heckePolyOp (finRightRep E t) hw X y) =
        qPochhammer w.q k (a.frobValue n (star w) * X) •
          heckePolyOp (finRightRep E s) hw
            (w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X)
            (lift (pairThetaKer S T a b).swap f y) := by
  -- The groups change roles. The Hecke polynomial of `T` moves from `y` to the datum `f`, from `w`
  -- to `star w`, where the identity for the vacuum turns it into the polynomial of `S` at `w`.
  set Θ : ThetaKernel (𝒮 (S.hom T)) T S := (pairThetaKer S T a b).swap
  let ρ : Representation ℂ (Gf E m) T.rapidFunctions.toSubmodule :=
    T.rapidFunctions.toRepresentation
  lift y to T.rapidFunctions.toSubmodule using hy_rapid
  -- The map `Θ.liftBilin` that sends a datum to the operator `y ↦ lift Θ f y` is equivariant.
  have h_equiv (g : Gf E n) (h : Gf E m) :
      Θ.liftBilin (pairWeil S T a b ((1, g), 1, h) f) =
        Representation.linHom 1 (finRightRep E s) g (ρ.linHom 1 h (Θ.liftBilin f)) := by
    ext ⟨v, hv_aut, hv_rapid⟩ x
    change lift Θ (Θ.ω ((1, h), (1, g)) f) v x =
      lift Θ f (fun u : G E t ↦ v (u * (1, h⁻¹))) (x * (1, g))
    rw [Θ.lift_equivariant (hv_aut.comp_mul_right (1, h⁻¹)) f (1, h) (1, g) x]
    simp [mul_assoc, Prod.mk_one_one]
  obtain ⟨h_source, h_target, h_transfer⟩ :=
    hecke_transfer_of_equivariant hk ha hb hw.star hf Θ.liftBilin
      (Representation.linHom 1 (finRightRep E s)) (ρ.linHom 1) h_equiv
  rw [sphericalAt, maxCompactAt, Gf.supportedOn_star] at h_source h_target
  have h_sph : Θ.liftBilin f y ∈ sphericalAt (finRightRep E s) w :=
    fun κ ↦ LinearMap.congr_fun (h_source κ) y
  refine ⟨h_sph, fun X ↦ ?_⟩
  set X' : ℂ := w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X
  have hy_sph' : y ∈ sphericalAt ρ w := fun κ ↦ Subtype.ext (hy_sph κ)
  have h_coe : heckePolyOp (finRightRep E t) hw X y = ↑(heckePolyOp ρ hw X y) :=
    (map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl).symm
  -- Evaluation of an operator at a function is an invariant pairing.
  have h_adjoint : Θ.liftBilin f (heckePolyOp ρ hw X y) =
      heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) y :=
    heckePolyOp_adjoint hw .applyₗ hy_sph' h_target (by simp) X
  have h_vacuum : heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) =
      qPochhammer w.q k (a.frobValue n (star w) * X) •
        heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) := by
    simpa [X'] using h_transfer X
  -- Evaluation at `y` commutes with the action of the group of `S` on the values.
  have h_eval : heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) y =
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y) :=
    map_heckePolyOp (.applyₗ y) X' (by simp)
  rw [h_coe]
  change Θ.liftBilin f (heckePolyOp ρ hw X y) =
    qPochhammer w.q k (a.frobValue n (star w) * X) •
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y)
  rw [h_adjoint, h_vacuum, LinearMap.smul_apply, h_eval]

/-- Let S and T be hermitian spaces of ranks n and m = n + k, and let a, b be automorphic characters
whose base changes are unramified at the split place w of norm q. Let f in 𝒮(Hom(S, T)) be fixed by
`projOn {w}`, and let ω = `New.pairWeil` S T a b, (g, h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹). Let B :
M × W → Z be bilinear, where M is a submodule containing f, with ω(g, h)f ∈ M and ρ(h)B(f,
v) = B(ω(g, h)f, π(g)v) for finite g, h. If v is spherical at w and each Hecke polynomial
`New.heckePolyOp`(X) acts on it by p(X), then B(f, v) is spherical at w with eigenvalue
∏_{l<k}(1 − q^l αX) · p(q^k αβ⁻¹X). Here α = `a.frobValue n w`, β = `b.frobValue m w`, and
`c.frobValue N w` = χ(ϖ_w) q^{N/2} with χ(x) = c(x/x̄) υ(x)^{−N}. -/
lemma hasHeckePolynomial_of_pairing (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {ρ : Representation ℂ (Gf E m) Z} {M : Submodule ℂ (𝒮 (S.hom T))} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z)
    (hfM : f ∈ M)
    (hB : ∀ (g : Gf E n) (h : Gf E m) (v : W), ∃ Ψ : M,
      Ψ.val = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, hfM⟩ v) = B Ψ (π g v))
    {v : W} (hv : HasHeckePolynomial π hw p v) :
    HasHeckePolynomial ρ hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (B ⟨f, hfM⟩ v) := by
  obtain ⟨hv_sph, hv_hecke⟩ := hv
  obtain ⟨h_sph, h_hecke⟩ := hecke_transfer_of_pairing hk ha hb hw hf B hfM hB hv_sph
  exact ⟨h_sph, by simpa [hv_hecke, mul_smul] using h_hecke⟩

/-- Let w be split with norm q, let S have rank n and T rank m = n + k, and let a and b be
unramified at w. Let f in 𝒮(Hom(S, T)) be fixed by P^{w} (`projOn {w}`) and be an arrow e → e'
(`New.IsArrow`) for the theta kernel `pairThetaKer S T a b`, where e, e' are functions on G_∞. If
the form y of type e is spherical at w with Hecke eigenvalue p(X), so is its lift `formLift … f y`
(the theta lift, a pairing of data and forms, equivariant for `formRep` because f is an arrow), with
eigenvalue ∏_{l<k}(1 − q^l αX)·p(q^k αβ⁻¹X), where α = `a.frobValue n w` and
β = `b.frobValue m w`. -/
lemma hasHeckePolynomial_formLift (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {y : S.Form e}
    (hA : IsArrow (pairThetaKer S T a b) e e' f) (hy : HasHeckePolynomial (S.formRep e) hw p y) :
    HasHeckePolynomial (T.formRep e') hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (formLift (pairThetaKer S T a b) e e' f y) := by
  -- The theta lift is a pairing defined on all data, invariant by `IsArrow.formRep_formLift`.
  exact hasHeckePolynomial_of_pairing hk ha hb hw hf
    ((formLift (pairThetaKer S T a b) e e').domRestrict ⊤) Submodule.mem_top
    (by simp [← hA.formRep_formLift]) hy

end SiegelWeil

/-! ### The Hecke polynomial of a character -/

/-- Let w be a split place of norm q, and let ρ be a character of [U(1)] whose base change
x ↦ ρ(x/x̄) is unramified at w. A vector v on which the finite adelic unitary group of rank n acts
by g ↦ ρ(det g) is spherical at w, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l cX), where
c is the value of the base change of ρ at the uniformiser of w. In rank one this is 1 − cX. -/
lemma SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det (hw : w.IsSplit) {s : n → ℤˣ}
    {ρ : AutChar E} (hρ : CharUnramifiedAt ρ.baseChange.finPart w) {v : W}
    (hv : ∀ g : Gf E n, π g v = (ρ.val (detFin s g) : ℂ) • v) :
    HasHeckePolynomial π hw
      (fun X : ℂ ↦ qPochhammer w.q (card n) (ρ.baseChange.atUniformizer w * X)) v := by
  -- The coset representative of `U` scales `v` by `c ^ dim U`, so the Hecke polynomial at `X` acts
  -- by the sum of its coefficients at `c * X`, which the `q`-binomial theorem evaluates.
  set c : ℂ := ρ.baseChange.atUniformizer w
  have h_sph : v ∈ sphericalAt π w := fun k ↦ by
    simp [hv, hρ.det_maxCompactAt_eq_one hw k.property]
  have h_rep (U : Submodule (ResField w) (n → ResField w)) :
      (ρ.val (detFin s (ofSplitPlace hw (transposeGL (basicCosetRep U)))) : ℂ) =
        c ^ Module.finrank (ResField w) U := by
    -- The determinant of the representative has order `dim U` at `w`.
    obtain ⟨⟨-, -, h_det⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq U
    rw [detFin_of_mem_supportedOn, detOn_eq_prod, prod_singleton,
      ← AutChar.baseChange_apply_coe_toFun,
      hρ.apply_locFullIdele]
    · simp [h_det, c]
    · simp [hw]
    · simp
  have h_coeff (X : ℂ) (U : Submodule (ResField w) (n → ResField w)) :
      heckePolyCoeff X U * c ^ Module.finrank (ResField w) U = heckePolyCoeff (c * X) U := by
    rw [heckePolyCoeff, heckePolyCoeff, ← mul_neg, mul_pow]
    ring
  refine ⟨h_sph, fun X ↦ ?_⟩
  have h_binom :
      ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff (c * X) U =
        qPochhammer w.q (card n) (c * X) := by
    simpa [card_ResField] using q_binomial_submodule n (ResField w) ⊤ (c * X)
  calc heckePolyOp π hw X v
      = ∑ U : Submodule (ResField w) (n → ResField w),
          heckePolyCoeff X U • π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v :=
        (heckePolyOp_eq_sum hw h_sph X).left
    _ = ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff (c * X) U • v := by
        simp only [hv, h_rep, smul_smul, h_coeff]
    _ = qPochhammer w.q (card n) (c * X) • v := by rw [← sum_smul, h_binom]

/-- At a split place w of norm q, a vector fixed by the finite adelic unitary group of rank n is
spherical, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l X). -/
lemma SiegelWeil.hasHeckePolynomial_qPochhammer (hw : w.IsSplit) {v : W}
    (hv : ∀ g : Gf E n, π g v = v) :
    HasHeckePolynomial π hw (qPochhammer w.q (card n)) v := by
  simpa [atUniformizer] using
    hasHeckePolynomial_of_apply_eq_smul_det hw (ρ := 1) (s := 1) (fun u _ ↦ by simp)
      (by simpa using hv)

end Transfer

/-! ### A maximum principle -/

/-- Maximum principle. Let v be a real function bounded above, let finitely many a_i satisfy
∑|a_i| < l, and let l·v(g) ≤ ∑|a_i| v(r(g,i)) for all g. Then v ≤ 0. -/
lemma SiegelWeil.maximum_principle {G ι : Type*} [Fintype ι] {v : G → ℝ}
    (hv_bdd : BddAbove (Set.range v)) {l : ℝ} (a : ι → ℂ) (r : G → ι → G)
    (h_sum_lt : ∑ i : ι, ‖a i‖ < l) (h_le : ∀ g : G, l * v g ≤ ∑ i : ι, ‖a i‖ * v (r g i))
    (g : G) : v g ≤ 0 := by
  -- Taking the supremum over `g` gives `l * sup v ≤ (∑ i, ‖a i‖) * sup v`, so `sup v ≤ 0`.
  have : Nonempty G := ⟨g⟩
  have hl_nonneg : 0 ≤ l := le_trans (by positivity) h_sum_lt.le
  have h_sup : l * ⨆ g, v g ≤ (∑ i, ‖a i‖) * ⨆ g, v g := by
    rw [Real.mul_iSup_of_nonneg hl_nonneg]
    refine ciSup_le fun g ↦ ?_
    grw [h_le g, le_ciSup hv_bdd, ← sum_mul]
  nlinarith [le_ciSup hv_bdd g]

end New

end GrhPort3

-- Lib.SiegelWeil.Formula.LagrangianZeroTerms
section GrhPort4

/-!
# Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals

Let `S` and `T` be hermitian spaces. The two unitary groups act by `New.SiegelWeil.splitWeil S T` on
the function space of `Hom(S, T)`. The file defines complete splittings of `S`, Lagrangians and the
zero term of a Lagrangian: the mean of `θ (ϱ z f)` over the maps `z : S → T` vanishing on it, adelic
modulo rational, where `ϱ z` is the Heisenberg translation by `z`. It computes the norm of the zero
term `P.lagrangian.zeroTerm T` of a splitting `P` under the parabolic, and bounds it along the
normalised torus of a second splitting. It then shows, by the Hecke maximum principle, that a
continuous invariant functional vanishes if it is dominated by the norms of the zero terms of the
vacuum and `rank T > rank S > 0`.

## Main definitions and results

* `New.SiegelWeil.CompleteSplitting S p`: splittings of `S` into `p` hyperbolic planes;
  `New.SiegelWeil.Lagrangian S`: Lagrangians. Every Lagrangian comes from a splitting
  (`New.SiegelWeil.Lagrangian.exists_completeSplitting`), and one is chosen for each
  (`New.SiegelWeil.Lagrangian.chosenSplitting`).
* `New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm`: the value `f[x]` in the model
  of a splitting, and the zero term `f[0]` of a Lagrangian, which depends on the Lagrangian only
  (`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`).
* `New.SiegelWeil.theta_normalisedTorus_le`: if `rank T > rank S`, an integrable bound for theta,
  uniform along the torus `New.SiegelWeil.normalisedTorus`.
* `New.SiegelWeil.norm_zeroTerm_parabolic_mul`: an element `g` with `g k = k a` multiplies the norm
  of the zero term by `√|det a| ^ rank T`.
* `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le`: an upper bound, along the normalised torus
  `New.SiegelWeil.normalisedTorus T P x`, for the zero term of a second splitting.
* `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm`: let `S` have even positive rank less than that of
  `T`, with summable zero terms. A continuous functional `ℓ` that is invariant under the group of
  `T` and is dominated, up to an additive constant, by the sum of the norms of the zero terms of the
  translated vacuum is zero.

Notions from other files:
* `New.pairWeil`: the representation `(g, h) ↦ a (det h) b (det g)⁻¹ ω (x ↦ h x g⁻¹)` of the product
  of the two adelic unitary groups on the function space of `Hom(S, T)`.
* `New.Space.Splitting.homSource`, `New.Space.Splitting.homSlice`: the splitting of `Hom(S, T)` over
  `Hom(S₁, T)` induced by a splitting of `S` over `S₁`, and the term `f ↦ f[x]` of its mixed model
  at an adelic matrix `x`.
* `New.Space.schrodingerOp`: the operator on `𝒮 V` attached to a function `Ψ` above a set of split
  places; the indicator `New.boxIndicator` gives the projection `New.Space.projOn` on the vacua
  there.

## Relation to the literature

Known; see `Lib.SiegelWeil.Formula.WeilRange` for sources.
-/

noncomputable section

/-!
## Splittings, Lagrangians and zero terms

A splitting `D : S.Splitting S₁ p` consists of dual isotropic frames `D.k`, `D.l` and an isometry
`D.i` from `S₁` to their complement; `θ _` on the space of rank zero turns a vector into a number.
-/

section Lagrangians

namespace New.SiegelWeil

open Matrix WeilData Space Splitting ENNReal Fintype Filling Subsingleton New.Core MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

/-- The type of splittings of `S` into `p` hyperbolic planes with zero-dimensional complement, that
is, of decompositions `S = l E ^ p ⊕ k E ^ p` with dual isotropic frames `l`, `k`. -/
abbrev CompleteSplitting : Type := S.Splitting (stdSpace E Empty) p

/-- The Weil representation of the pair `(S, T)` on the function space of `Hom(S, T)`, twisted by
the character `upsilonU1 ^ (n / 2)` of `det h`, where `n` is the rank of `S` and `n / 2` is rounded
down. In `splitWeil S T (g, h)` the element `g` is in the group of `S` and `h` in that of `T`. For
split `S` this twist makes the group of `T` act on slices by substitution alone
(`New.SiegelWeil.mixedValue_splitWeil`). -/
abbrev splitWeil : G E s × G E t →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  pairWeil S T (1 * upsilonU1 ^ (card n / 2)) 1

/-- The type of Lagrangians of `S`: subspaces `L` of `E ^ n` that are equal to their own orthogonal
complement for the form `x* J y` of `S`. -/
abbrev Lagrangian : Type :=
  {L : Submodule E (n → E) // ∀ y : n → E, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S.J *ᵥ y = 0}

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

lemma homSlice_zero : D₁.homSlice T 0 = (D₁.homSource T).zeroTerm := by
  ext
  simp [homSlice]

attribute [scoped simp] homSlice_zero

omit [WeilData E] [DecidableEq n] in
@[local simp↓]
lemma forall_colSpan_dot_eq_zero_iff {y : n → E} :
    (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔ Aᴴ *ᵥ y = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ h (A.col j) ⟨Pi.single j 1, A.mulVec_single_one j⟩, ?_⟩
  rintro h _ ⟨a, rfl⟩
  simp [star_mulVec_dotProduct, h]

/-- Let `D₁` be a splitting of `S` over `S₁`, with isotropic frame `k` and embedding `i` of `S₁`.
Every vector orthogonal to the columns of `k` has the form `k a + i w`. -/
lemma exists_mulVec_add_mulVec_of_orthogonal (y : n → E) (hy : D₁.kᴴ *ᵥ S.J *ᵥ y = 0) :
    ∃ (a : r → E) (w : n₁ → E), D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
  -- The frame `(l, k, i)` has an invertible Gram matrix and is square, so it spans. Write
  -- `y = l b + k a + i w`; orthogonality to `k` gives `b = 0`.
  let M : Matrix n ((r ⊕ r) ⊕ n₁) E := fromCols (fromCols D₁.l D₁.k) D₁.i
  have h_gram : IsUnit (Mᴴ * S.J * M) := by simp only [M, D₁.gram_eq_hyperbolicSum, isUnit_J]
  obtain ⟨X, hXM⟩ : HasLeftInv M := .of_isUnit_gram h_gram
  have hMX : M * X = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp +arith [D₁.card_eq])).1 hXM
  obtain ⟨b, a, w, rfl⟩ :
      ∃ (b a : r → E) (w : n₁ → E), D₁.l *ᵥ b + D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    have h_span : M *ᵥ X *ᵥ y = y := by rw [mulVec_mulVec, hMX, one_mulVec]
    rw [fromCols_mulVec, fromCols_mulVec] at h_span
    exact ⟨(X *ᵥ y) ∘ .inl ∘ .inl, (X *ᵥ y) ∘ .inl ∘ .inr, (X *ᵥ y) ∘ .inr, h_span⟩
  have hb : b = 0 := by simpa [mulVec_add, ← Matrix.mul_assoc] using hy
  exact ⟨a, w, by simp [hb]⟩

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J) (x : p → ℕ)

/-- For a complete splitting `P` of `S` and an adelic matrix `x`, the continuous functional
`f ↦ f[x]`: the slice of `f` at `x`, which is a number, the value at `x` in the Schrödinger model
attached to `P`. -/
def mixedValue (x : Matrix m p (𝔸 E)) : 𝒮 (S.hom T) →L[ℂ] ℂ :=
  θ ((stdSpace E Empty).hom T) ∘L P.homSlice T x

/-- The Lagrangian `k E ^ p` spanned by the columns of the frame `k` of a complete splitting `P`. -/
def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using
                     exists_mulVec_add_mulVec_of_orthogonal P⟩

omit [WeilData E] in
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} (h_le : L.val ≤ L') : L = L' :=
  Subtype.ext (h_le.antisymm fun y hy ↦
    (L.property y).2 fun x hx ↦ (L'.property y).1 hy x (h_le hx))

open Lagrangian CompleteSplitting

/-- Every Lagrangian `L` of `S` is the span of the isotropic frame `k` of a splitting `P` of `S`
into `r` hyperbolic planes, for some natural number `r`. -/
lemma Lagrangian.exists_completeSplitting (L : Lagrangian S) :
    ∃ (r : ℕ) (P : CompleteSplitting S (Fin r)), P.lagrangian = L := by
  -- Extend a basis `k` of `L` to a splitting `S = ⟨k, l⟩ ⊥ V`. The space `V` is orthogonal to
  -- `L`, so lies in `L`; then its invertible Gram matrix is zero, and `V` has rank zero.
  obtain ⟨k, k_linv, k_range⟩ := exists_hasLeftInv_colSpan_eq L.val
  have mem_iff {y : n → E} : y ∈ colSpan k ↔ (kᴴ * S.J) *ᵥ y = 0 := by
    rw [← mulVec_mulVec, ← forall_colSpan_dot_eq_zero_iff, k_range]
    exact L.property y
  have isotropic : kᴴ * S.J * k = 0 :=
    ext_col fun j ↦ mem_iff.1 ⟨Pi.single j 1, k.mulVec_single_one j⟩
  obtain ⟨d, ε, V, D, rfl⟩ := S.exists_splitting k_linv isotropic
  cases d with
  | zero =>
    let P : CompleteSplitting S (Fin (Module.finrank E L.val)) := by
      use D.k, D.l, 0 <;> simp [D.card_eq, ← ext_iff]
    exact ⟨Module.finrank E L.val, P, Subtype.ext k_range⟩
  | succ d =>
    obtain ⟨c, hc⟩ : ∃ c, D.k * c = D.i :=
      exists_mul_eq_of_col_mem_range fun j ↦ mem_iff.2 (congrArg (col · j) D.gram_ki)
    have h_zero : V.J = 0 :=
      calc V.J = D.iᴴ * S.J * (D.k * c) := by rw [hc, D.gram_ii]
        _ = 0 := by rw [← Matrix.mul_assoc, D.gram_ik, Matrix.zero_mul]
    exact absurd h_zero V.isUnit_J.ne_zero

/-- A natural number `r` and a splitting of `S` into `r` hyperbolic planes whose isotropic frame `k`
spans the Lagrangian `L`, chosen once. -/
def Lagrangian.completeSplitting :
    {P : Σ r : ℕ, CompleteSplitting S (Fin r) // P.snd.lagrangian = L} :=
  Nonempty.some <| by
    obtain ⟨r, P, hP⟩ := L.exists_completeSplitting
    exact ⟨⟨r, P⟩, hP⟩

/-- The number of hyperbolic planes in the splitting chosen for the Lagrangian `L`. -/
abbrev Lagrangian.numPlanes : ℕ := L.completeSplitting.val.fst

/-- The complete splitting of `S` chosen for the Lagrangian `L`; its frame `k` spans `L`
(`New.SiegelWeil.Lagrangian.lagrangian_chosenSplitting`). -/
abbrev Lagrangian.chosenSplitting : CompleteSplitting S (Fin L.numPlanes) :=
  L.completeSplitting.val.snd

lemma Lagrangian.lagrangian_chosenSplitting (L : Lagrangian S) :
    L.chosenSplitting.lagrangian = L :=
  L.completeSplitting.property

/-- The zero term along a Lagrangian `L`: the value at `0` in the Schrödinger model of the chosen
complete splitting `L.chosenSplitting`, whose frame `k` spans `L`. It sends `f` to the mean of
`θ (ϱ z f)` over the maps `z : S → T` that vanish on `L`, adelic modulo rational
(`New.Space.Splitting.zeroTerm_apply`). -/
def Lagrangian.zeroTerm : 𝒮 (S.hom T) →L[ℂ] ℂ := mixedValue T L.chosenSplitting 0

/-- For a complete splitting `P` of `S`, the zero term along its Lagrangian is the value `f[0]` in
the Schrödinger model of `P`, so it does not depend on the splitting chosen. Here `P.homSource T` is
the induced splitting of `Hom(S, T)`, and `θ` on the space of rank zero turns a vector into a
number. -/
lemma zeroTerm_lagrangian_eq_theta (f : 𝒮 (S.hom T)) :
    P.lagrangian.zeroTerm T f = θ ((stdSpace E Empty).hom T) ((P.homSource T).zeroTerm f) := by
  -- The frame `P.k` lies in the span of the chosen frame `Q.k`, so is orthogonal to it.
  let Q : CompleteSplitting S (Fin P.lagrangian.numPlanes) := P.lagrangian.chosenSplitting
  have hQ : Q.lagrangian = P.lagrangian := P.lagrangian.lagrangian_chosenSplitting
  obtain ⟨c, hc⟩ : ∃ c, Q.k * c = P.k := exists_mul_eq_of_col_mem_range fun j ↦
    (congrArg Subtype.val hQ).ge ⟨Pi.single j 1, mulVec_single_one P.k j⟩
  have h_orth : Q.kᴴ * S.J * P.k = 0 := by simp [← hc, ← Matrix.mul_assoc]
  have h_congr : (Q.homSource T).zeroTerm = (P.homSource T).zeroTerm :=
    P.zeroTerm_homSource_congr T h_orth (Subsingleton.elim Q.i P.i)
  change mixedValue T Q 0 f = _
  simp [mixedValue, h_congr]

/-- For a rational isometry `γ` of `S`, the splitting of `S` with no hyperbolic planes whose
complement is `S` itself, mapped in by `γ`. -/
def isometrySplitting : S.Splitting S Empty := by
  use 0, 0, γ <;> simp [↓← mem_U, ← ext_iff]

/-- For a rational isometry `γ` of `S`, the zero term on `Hom(S, T)` of the splitting without planes
given by `γ` is the Weil operator of `(γ⁻¹, 1)`, where `S.ratEmbed` embeds the rational points. -/
lemma zeroTerm_isometrySplitting (f : 𝒮 (S.hom T)) :
    ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T (S.ratEmbed γ⁻¹, 1) f := by
  -- A rational point acts by a change of variables, and the mean in `zeroTerm` is over a point.
  have h_iCoord : (isometrySplitting γ).iCoord = (S.ratEmbed γ⁻¹).adeleMatrix := by
    rw [map_inv, G.adeleMatrix_inv, iCoord,
      show (isometrySplitting γ).iAdelic = (S.ratEmbed γ).adeleMatrix from rfl]
  ext y
  rw [Splitting.zeroTerm_apply, pairWeil_of_mem_Gamma S T _ _ (by simp [Γ]) (one_mem _),
    homSource_iAdelic, h_iCoord, eq_zero (kAdelic _)]
  simp

/-- Let `P` be a complete splitting of `S` with frame `k` and `γ` a rational isometry. The zero term
along the Lagrangian spanned by `γ k`, that of the splitting `P` moved by `γ`, is the zero term
along the Lagrangian of `P` taken after the Weil operator of `(γ⁻¹, 1)`. -/
lemma zeroTerm_lagrangian_isometrySplitting_comp (f : 𝒮 (S.hom T)) :
    (lagrangian ((isometrySplitting γ).comp P)).zeroTerm T f =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed γ⁻¹, 1) f) := by
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp, zeroTerm_lagrangian_eq_theta,
    ← zeroTerm_isometrySplitting]

/-- For a complete splitting `P` of `S` and an isotropic frame `A` with a left inverse, some
rational isometry `γ` makes the columns of `γ P.k` orthogonal to those of `A`. -/
lemma exists_isometry_orthogonal (hA : HasLeftInv A) (h_isotropic : Aᴴ * S.J * A = 0) :
    ∃ γ : U S.J, Aᴴ * S.J * (γ.val.val * P.k) = 0 := by
  -- `A` extends to a splitting of `S`, which has rank `2 * card p`.
  have card_le : card r ≤ card p := by
    obtain ⟨d, ε, V, D, -⟩ := S.exists_splitting hA h_isotropic
    have hP : card n = 2 * card p := by simpa using P.card_eq
    linarith [D.card_eq]
  obtain ⟨ι⟩ : Nonempty (r ↪ p) := Function.Embedding.nonempty_of_card_le card_le
  -- By Witt's theorem some `γ` takes the columns `ι` of the isotropic frame `P.k` to `A`.
  let k' : Matrix n r E := P.k.submatrix id ι
  have h_linv : (P.lᴴ * S.J).submatrix ι id * k' = 1 := (show
    (P.lᴴ * S.J * P.k).submatrix ι ι = 1 by simp)
  have h_orth : k'ᴴ * S.J * P.k = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι id = 0 by simp)
  have h_gram : k'ᴴ * S.J * k' = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι ι = 0 by simp)
  obtain ⟨γ, hγ⟩ : ∃ γ : U S.J, γ.val.val * k' = A :=
    S.witt ⟨_, h_linv⟩ hA (h_gram.trans h_isotropic.symm)
  exact ⟨γ, by rw [← hγ, U.gram_invariant, h_orth]⟩

/-- Let `D₁` split `S` over `S₁`, and let `L` be a Lagrangian of `S` that contains the columns of
`D₁.k`. The preimage of `L` under the embedding `D₁.i` is its own orthogonal complement in `S₁`. -/
lemma mem_comap_iff_forall_dot_eq_zero {L : Lagrangian S} (hL : colSpan D₁.k ≤ L) (y : n₁ → E) :
    y ∈ L.val.comap D₁.i.mulVecLin ↔
      ∀ x ∈ L.val.comap D₁.i.mulVecLin, star x ⬝ᵥ S₁.J *ᵥ y = 0 := by
  have h_isometry (a : r → E) (w : n₁ → E) :
      star (D₁.k *ᵥ a + D₁.i *ᵥ w) ⬝ᵥ S.J *ᵥ D₁.i *ᵥ y = star w ⬝ᵥ S₁.J *ᵥ y := by
    simp [star_mulVec_dotProduct, ← Matrix.mul_assoc]
  rw [Submodule.mem_comap, mulVecLin_apply, L.property]
  refine ⟨fun h w hw ↦ by simpa [← h_isometry 0 w] using h (D₁.i *ᵥ w) hw, fun h x hx ↦ ?_⟩
  -- A vector of `L` is orthogonal to `k`, so is `k a + i w`, and `i w` lies in `L`.
  have h_orth : D₁.kᴴ *ᵥ S.J *ᵥ x = 0 :=
    forall_colSpan_dot_eq_zero_iff.1 fun z hz ↦ (L.property x).1 hx z (hL hz)
  obtain ⟨a, w, rfl⟩ := exists_mulVec_add_mulVec_of_orthogonal D₁ x h_orth
  have hw : D₁.i *ᵥ w ∈ L.val := (add_mem_cancel_left (hL ⟨a, rfl⟩)).1 hx
  rw [h_isometry, h w hw]

/-- Let `D₁` be a Witt decomposition `S = (l E^r ⊕ k E^r) ⊥ S₁` with isotropic frame `D₁.k`. The
Lagrangians of `S₁` are in bijection with the Lagrangians of `S` that contain the columns of `D₁.k`.
The zero term of the image is the zero term in `S₁` composed with the zero term
`𝒮(Hom(S,T)) → 𝒮(Hom(S₁,T))` along the induced splitting `D₁.homSource T`. Here the zero term along
`L` sends `f` to the mean of `θ(ϱ z f)` over the maps `z` vanishing on `L`, adelic modulo
rational. -/
lemma exists_lagrangian_equiv_containing :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // colSpan D₁.k ≤ L},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  -- A Lagrangian `L₁` of `S₁` goes to the span of `k` and `i L₁`; a Lagrangian `L` that contains
  -- `k` goes back to its preimage under `i`.
  let up (L : Lagrangian S₁) : Lagrangian S := lagrangian (D₁.comp L.chosenSplitting)
  let down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : Lagrangian S₁ :=
    ⟨L.val.val.comap D₁.i.mulVecLin, mem_comap_iff_forall_dot_eq_zero D₁ L.property⟩
  have mem_up (L : Lagrangian S₁) (y : n → E) :
      y ∈ (up L).val ↔ ∃ a : r → E, ∃ w ∈ L.val, D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    conv_rhs => rw [← L.lagrangian_chosenSplitting]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ∘ .inl, _, ⟨x ∘ .inr, rfl⟩, by simp [Splitting.comp]⟩
    · rintro ⟨a, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a ⊕ᵥ b, by simp [Splitting.comp]⟩
  have le_up (L : Lagrangian S₁) : colSpan D₁.k ≤ up L :=
    fun _ ⟨a, ha⟩ ↦ (mem_up L _).2 ⟨a, 0, zero_mem _, by simpa using ha⟩
  have down_up (L : Lagrangian S₁) : down ⟨up L, le_up L⟩ = L :=
    (eq_of_le fun w hw ↦ (mem_up L (D₁.i *ᵥ w)).2 ⟨0, w, hw, by simp⟩).symm
  have up_down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : up (down L) = L :=
    eq_of_le fun y hy ↦ by
      obtain ⟨a, w, hw, rfl⟩ := (mem_up (down L) y).1 hy
      exact add_mem (L.property ⟨a, rfl⟩) hw
  refine ⟨⟨fun L ↦ ⟨up L, le_up L⟩, down, down_up, fun L ↦ Subtype.ext (up_down L)⟩, fun L f ↦ ?_⟩
  -- The zero term of the composite splitting is taken in two stages.
  change (lagrangian (D₁.comp L.chosenSplitting)).zeroTerm T f = _
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp]
  simp [Lagrangian.zeroTerm, mixedValue]

/-- Let `P.levi (a, 1)` be the Levi element that acts on the frame `P.k` by `a`, and let `h` be in
the group of `T`. In the Schrödinger model of `P` the pair acts by
`f[x] ↦ χ (det a)⁻¹ √|det a| ^ rank T f[h⁻¹ x a]`, where `χ = AutChar.spaceChar 1 (rank T)` is
a unitary character of the ideles, `|·|` is `ideleAbs` and `h⁻¹.adeleMatrix` is the matrix of
`h⁻¹`. -/
lemma mixedValue_splitWeil_levi (a : GL p (𝔸 E)) (h : G E t) (x : Matrix m p (𝔸 E))
    (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (P.levi (a, 1), h) f) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) *
        mixedValue T P (h⁻¹.adeleMatrix * x * a.val) f := by
  -- The complement of `P` has rank zero, so `h` acts trivially on its function space.
  have h_trivial (φ : 𝒮 ((stdSpace E Empty).hom T)) :
      pairWeil (stdSpace E Empty) T 1 1 (1, h) φ = φ := by
    simp [pairWeil, eq_one (G.onHom _)]
  simp only [mixedValue, splitWeil, ContinuousLinearMap.comp_apply, homSlice_levi, h_trivial,
    show card n / 2 = card p by simp [P.card_eq], map_smul, smul_eq_mul]

/-- The group of `T` acts in the Schrödinger model by substitution:
`(splitWeil S T (1, h) f)[x] = f[h⁻¹ x]`, where `f[x] = mixedValue T P x f`. -/
lemma mixedValue_splitWeil (h : G E t) (x : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (1, h) f) = mixedValue T P (h⁻¹.adeleMatrix * x) f := by
  simpa [Prod.mk_one_one] using mixedValue_splitWeil_levi T P 1 h x f

/-- The theta function in the Schrödinger model of `P`: `θ (splitWeil S T (1, h) f)` is the sum of
the slices `f[h⁻¹ ξ]` over the rational matrices `ξ`, which `T.x⁻¹` puts in standard coordinates. -/
lemma hasSum_mixedValue_theta_splitWeil (h : G E t) (f : 𝒮 (S.hom T)) :
    HasSum (fun ξ : Matrix m p E ↦ mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) f)
      (θ (S.hom T) (splitWeil S T (1, h) f)) := by
  simp only [← mixedValue_splitWeil]
  exact P.hasSum_theta_homSlice T _

/-- For `x : p → ℕ`, the operator `2 ^ (-d * rank T * ∑ i, x i) • splitWeil S T (P.levi (δ, 1), 1)`,
where `d` is the number of infinite places and `δ = New.Core.dyadicDiag x` is diagonal with entries
`2 ^ x i` at the infinite places and `1` at the finite places. -/
def normalisedTorus : 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  (((2 ^ Core.numInfPlaces E) ^ ∑ i : p, x i) ^ card m : ℂ)⁻¹ •
    splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)

/-- For a complete splitting `P` of `S`, the normalised torus operator `normalisedTorus T P x` on
the function space of `Hom(S, T)` is the identity at `x = 0`. -/
@[simp]
lemma normalisedTorus_zero : normalisedTorus T P 0 = 1 := by
  simp [normalisedTorus, dyadicDiag, ← Pi.one_def, Prod.mk_one_one]

/-- The normalising factor of `normalisedTorus T P x` cancels `√|det δ| ^ rank T` for
`δ = New.Core.dyadicDiag x`: the value at `y` of the image of `f` has the norm of `f[y δ]`. -/
lemma norm_mixedValue_normalisedTorus (y : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    ‖mixedValue T P y (normalisedTorus T P x f)‖ =
      ‖mixedValue T P (y * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val) f‖ := by
  simp [normalisedTorus, mixedValue_splitWeil_levi, ideleAbs_det_dyadicDiag_natCast,
    Real.sqrt_sq_eq_abs, Circle.norm_coe, field]

/-- Let `P` be a complete splitting of `S` into `p` planes and let the rank of `T` exceed `2 p`.
There is a measurable function `N` on the group of `T`, with finite integral for `T.quotMeasure`
(the measure that computes integrals over the quotient by the rational points), such that the theta
functional `θ` satisfies `‖θ (splitWeil S T (1, h) (A x f))‖ ≤ N h * ‖f‖` for all `h`, `f` and
`x : p → ℕ`, where `A x = normalisedTorus T P x`. At `x = 0` this is the convergence of the theta
integral in the Siegel–Weil formula; the bound is uniform in the torus element.

Compare Weil's convergence criterion for the theta integral of a unitary dual pair; the hypothesis
here, that `T` has rank above `2 p`, is stronger than Weil's condition on the Witt index of `T`. -/
lemma theta_normalisedTorus_le (hm : 2 * card p < card m) :
    ∃ N : G E t → ℝ≥0∞,
      Measurable N ∧
      ∫⁻ h : G E t, N h ∂T.quotMeasure ≠ ⊤ ∧
      ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
        ‖θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by
  -- Expand `θ` as a sum over rational matrices `ξ`. The term of `ξ` is read at `pt ξ = h⁻¹ ξ δ`
  -- with `δ = dyadicDiag x`, so `exists_tsum_slice_le` bounds the sum by `M * ‖f‖` times the
  -- number of `ξ` with `pt ξ` in a compact set `Ω`. For these, `h⁻¹ ξ` lies in a compact set `B`
  -- independent of `x`.
  obtain ⟨Ω, hΩ, M, hM⟩ :
      ∃ Ω : Set (m × p → 𝔸 E), IsCompact Ω ∧ ∃ M : NNReal,
        ∀ {ι : Type} [AddGroup ι] (φ : ι →+ m × p → 𝔸 E) (f : 𝒮 (S.hom T)),
          ∑' ξ : ι, ‖(P.homSource T).slice (φ ξ) f‖ₑ ≤ (φ ⁻¹' Ω).encard * M * ‖f‖ₑ :=
    (P.homSource T).exists_tsum_slice_le
  let B : Set (Matrix m p (𝔸 E)) := (fun (a, (c : Matrix p p (𝔸 E))) ↦ vecToMatrix a * c) ''
    Ω ×ˢ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)).matrix
  have hB : IsCompact B :=
    (hΩ.prod isCompact_closedBall_prod_integral.matrix).image (by fun_prop [vecToMatrix])
  let near (h : G E t) : Set (Matrix m p E) :=
    {ξ | (T.toRatCoords h).val⁻¹.val * ξ.map toAdele ∈ B}
  have meas_mem (ξ : Matrix m p E) : MeasurableSet {h : G E t | ξ ∈ near h} :=
    (hB.isClosed.preimage_of_continuous
      (f := fun h : G E t ↦ T.x.val * (h⁻¹.adeleMatrix * T.x⁻¹.val) * ξ.map toAdele)).measurableSet
  have meas : Measurable fun h : G E t ↦ ((near h).encard : ℝ≥0∞) :=
    .comp .of_discrete (measurable_encard.comp (measurable_set_iff.2 fun ξ ↦ (meas_mem ξ).mem))
  refine ⟨fun h ↦ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M), meas.mul_const _, ?_,
    fun h x f ↦ ?_⟩
  · -- The count has a finite integral by reduction theory; here the rank condition is used.
    rw [lintegral_mul_const _ meas]
    exact mul_ne_top (T.lintegral_encard_ne_top hB fun _ ↦ hm) coe_ne_top
  let δ : GL p (𝔸 E) := dyadicDiag (x ·)
  let pt : Matrix m p E →+ m × p → 𝔸 E :=
    .mk' (fun ξ ↦ matrixToVec ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val))
      (by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul])
  -- The inverse of `δ` lies in the unit box.
  have preimage_sub : pt ⁻¹' Ω ⊆ near h :=
    fun ξ hξ ↦ ⟨(pt ξ, δ⁻¹.val), ⟨hξ, dyadicDiag_inv_mem x⟩, by simp [pt]⟩
  have term_eq (ξ : Matrix m p E) :
      ‖mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) (normalisedTorus T P x f)‖ₑ =
        ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
    have h_point : h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele) * δ.val =
        T.x⁻¹.val * ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val) := by
      simp [toRatCoords, G.adeleMatrix, ← Matrix.mul_assoc]
    rw [← ofReal_norm, norm_mixedValue_normalisedTorus, ofReal_norm, h_point, mixedValue,
      ContinuousLinearMap.comp_apply, homSlice_eq_slice, AddMonoidHom.mk'_apply]
  calc _ ≤ ∑' ξ, ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
        grw [← (hasSum_mixedValue_theta_splitWeil T P h _).tsum_eq, enorm_tsum_le_tsum_enorm]
        exact (tsum_congr term_eq).le
    _ ≤ ‖θ ((stdSpace E Empty).hom T)‖ₑ * ((pt ⁻¹' Ω).encard * M * ‖f‖ₑ) := by
        grw [← hM pt, ← ENNReal.tsum_mul_left, ← ContinuousLinearMap.le_opENorm]
    _ ≤ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M) * ‖f‖ₑ := by
        grw [Set.encard_mono preimage_sub]
        exact le_of_eq (by ring)

end New.SiegelWeil

end Lagrangians

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`New.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `New.Core.numInfPlaces E` is the number of infinite places.
-/

namespace New.SiegelWeil

open Matrix Fintype Space Splitting New.Core Real ContinuousLinearMap G Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

/-- Let `P` be a complete splitting of `S` with isotropic frame `k`. If `g` acts on the frame by
`a`, that is `g k = k a`, then a left factor `g` multiplies the norm of the zero term along the
Lagrangian of `P` by `√|det a| ^ card m`, where `card m` is the rank of `T`. -/
lemma norm_zeroTerm_parabolic_mul {g : G E s} {a : GL p (𝔸 E)} (hk : P.ActsOnFrame g a.val)
    (g' : G E s) (f : 𝒮 (S.hom T)) :
    ‖P.lagrangian.zeroTerm T (splitWeil S T (g * g', 1) f)‖ =
      √(ideleAbs a.det) ^ card m * ‖P.lagrangian.zeroTerm T (splitWeil S T (g', 1) f)‖ := by
  -- The complement of `P` has rank zero, so the block of `g` on it is `1`. Hence `g` multiplies
  -- the zero term by `√|det a| ^ card m` and a character of norm one.
  have h_scale (φ : 𝒮 (S.hom T)) : (P.homSource T).zeroTerm (splitWeil S T (g, 1) φ) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) •
        (P.homSource T).zeroTerm φ := by
    rw [splitWeil, show card n / 2 = card p by simp [P.card_eq],
      P.homSource_zeroTerm_pairWeil T 1 1 g 1 a hk (Subsingleton.elim _ _)]
    simp [Prod.mk_one_one]
  rw [← Prod.mk_one_mul_mk_one, ← rep_apply_apply, zeroTerm_lagrangian_eq_theta,
    zeroTerm_lagrangian_eq_theta, h_scale]
  simp [Circle.norm_coe, abs_of_nonneg]

/-- Let `D` split `V` completely (`V₀` has rank zero). For every `g`, the slice `D.slice x` of
`ω(g) vac` is the vacuum of `V₀` times a nonzero constant `c`, the standard additive character at
`-xᴴ z x / 2` for a hermitian matrix `z`, and `‖vacuumFn (γᴴ x)‖ ^ 2` for an invertible matrix `γ`;
the last factor is a Gaussian times the indicator of a lattice. -/
lemma _root_.New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty {n₀ : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
    (D : V.Splitting V₀ p) (g : G E s) :
    ∃ (c : ℂ) (z : Matrix p p (𝔸 E)) (γ : GL p (𝔸 E)),
      c ≠ 0 ∧
      zᴴ = z ∧
      ∀ x : p → 𝔸 E, D.slice x (V.ω g V.vacElem) =
        (c * stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x)) *
          ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  -- Write `g` as radical times Levi times adapted; the slices of the adapted vacuum are known, and
  -- the other two factors act on slices by a substitution and by the character.
  obtain ⟨c₀, b, γ, g₀, h, h_adapted : D.IsAdapted h 1,
      hg : g = D.radicalElement c₀ b * D.levi (γ, g₀) * h⟩ :=
    D.exists_eq_radicalElement_mul_levi_mul_isAdapted g
  obtain ⟨c, hc_ne, hc⟩ : ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω h V.vacElem) = (c * ‖vacuumFn x‖ ^ 2) • V₀.vacElem := by
    simpa using h_adapted.slice_omega_vacElem
  let z : Matrix p p (𝔸 E) := toAdele (2⁻¹ : E) • (b + bᴴ)
  have hz : zᴴ = z := by simp [z, add_comm]
  have h_sum : z + zᴴ = b + bᴴ := by
    rw [hz, ← add_smul, ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_smul]
  have h_centre : D.radicalElement c₀ b = D.radicalElement 0 z := by
    rw [Subsingleton.elim c₀ 0]
    exact G.ext_adeleMatrix (by simp only [radicalElement, G.adeleMatrix_ofMatrix, h_sum])
  obtain rfl : g₀ = 1 := G.ext_adeleMatrix (Subsingleton.elim _ _)
  refine ⟨(chiAdelic γ.det)⁻¹ * c, z, γ,
    mul_ne_zero (inv_ne_zero (chiAdelic.toHomUnits γ.det).ne_zero) hc_ne, hz, fun x ↦ ?_⟩
  let ψx : ℂ := stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x))
  calc D.slice x (V.ω g V.vacElem)
      = D.slice x (V.ω (D.radicalElement 0 z) (V.ω (D.levi (γ, 1)) (V.ω h V.vacElem))) := by
        rw [hg, h_centre, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    _ = ψx • (chiAdelic γ.det)⁻¹ • D.slice (γ.valᴴ *ᵥ x) (V.ω h V.vacElem) := by
        rw [D.slice_omega_radicalElement_zero hz, D.slice_omega_levi, map_one,
          one_apply_eq_self]
    _ = ((chiAdelic γ.det)⁻¹ * c * ψx * ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
        rw [hc, smul_smul, smul_smul]
        ring_nf

variable (T P)

/-- The zero term along the Lagrangian of a complete splitting `P` of `S` does not vanish on any
translate of the vacuum vector `vacElem` of `Hom(S, T)` by an element `g` of the group of `S`. -/
lemma norm_zeroTerm_vacElem_pos (g : G E s) :
    0 < ‖P.lagrangian.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖ := by
  -- Up to a character this is the zero term of the splitting `P.homSource T` of `S.hom T`; only
  -- that splitting and the image of `g` matter.
  suffices (P.homSource T).zeroTerm ((S.hom T).ω (onHom (g, 1)) (S.hom T).vacElem) 0 ≠ 0 by
    simpa [zeroTerm_lagrangian_eq_theta, pairWeil]
  generalize P.homSource T = D, onHom (g, 1) (s' := t) = g
  -- The zero term is the slice at `0`, where the character and the Gaussian take the value `1`.
  obtain ⟨c, z, γ, hc_ne : c ≠ 0, -, h_slice⟩ := D.exists_slice_omega_vacElem_of_isEmpty g
  have h_zero : D.zeroTerm ((S.hom T).ω g (S.hom T).vacElem) =
      c • ((stdSpace E Empty).hom T).vacElem := by
    simpa [slice_zero, vacuumFn] using h_slice 0
  have h_vac : ((stdSpace E Empty).hom T).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ Subsingleton.elim _ _), Fintype.prod_empty]
  simpa [h_zero, h_vac] using hc_ne

/-- The idele norm is bounded on the ideles that lie in a compact set `C` of adeles. -/
lemma exists_ideleAbs_le_of_isCompact {F : Type} [Field F] [CMType F] [WeilData F] {C : Set (𝔸 F)}
    (hC : IsCompact C) : ∃ R : ℝ, ∀ d : (𝔸 F)ˣ, d.val ∈ C → ideleAbs d ≤ R := by
  -- The ideles in `C` of norm at least `1`, read as `1 × 1` matrices, form a compact set.
  have h_compact : IsCompact {A : GL (Fin 1) (𝔸 F) |
      A.val ∈ (fun d : 𝔸 F ↦ !![d]) '' C ∧ 1 ≤ ideleAbs A.det} :=
    isCompact_setOf_le_ideleAbs_det (hC.image_of_continuous _) one_pos
  obtain ⟨R, hR⟩ := (h_compact.image_of_continuous fun A ↦ ideleAbs A.det).bddAbove
  refine ⟨max R 1, fun d hd ↦ (le_total (ideleAbs d) 1).elim le_max_of_le_right fun h_ge ↦ ?_⟩
  have h_det : (GeneralLinearGroup.scalar (Fin 1) d).det = d := Units.ext (by simp)
  rw [← h_det] at h_ge ⊢
  exact le_max_of_le_left (hR ⟨.scalar (Fin 1) d, ⟨⟨d, hd, by simp [← ext_iff]⟩, h_ge⟩, rfl⟩)

/-- Let `P` and `P'` be complete splittings of `S` into `p` and `r` planes, with frames `k` and
`k'`. Let `Z` be an adelic `r × n` matrix with `Z k' = 1`, and let `K` be a compact set in the group
of `S`. Let `normalisedTorus T P x` be the normalised action of the Levi element `δ(x)` of `P`
(`δ = New.Core.dyadicDiag`). There is a constant `R` such that, for all `g ∈ K`, all `x`, `u` in
`ℕ ^ p` with `Z g k δ(x) = Z g k δ(u)` and all `f`, the zero term along the Lagrangian of `P'` of
`splitWeil S T (g, 1) (normalisedTorus T P x f)` has norm at most
`R * ‖f‖ * 2 ^ (d * (∑ u - ∑ x) * card m)`. Here `d` is the number of infinite places and `card m`
is the rank of `T`. `splitWeil` is the Weil representation of the pair `(S, T)` on test functions on
`Hom(S, T)`. The zero term along `L` sends `f` to the mean of `θ (ϱ z f)` over the maps `z : S → T`
vanishing on `L`, adelic modulo rational. -/
lemma exists_zeroTerm_normalisedTorus_le {K : Set (G E s)} (Z : Matrix r n (𝔸 E))
    (hZ : Z * P'.kAdelic = 1) (hK : IsCompact K) :
    ∃ R : NNReal, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val =
        Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ u i : GL p (𝔸 E)).val →
      ∀ f : 𝒮 (S.hom T),
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ ≤
          R * ‖f‖ * ((2 ^ Core.numInfPlaces E) ^ (∑ i : p, u i - ∑ i : p, x i : ℤ)) ^ card m := by
  -- Write `g · levi (dyadicDiag x) · κ · k' = k' a` by Iwasawa. Then `det a / det (dyadicDiag u)`
  -- is the determinant of a block matrix that stays in a compact set, and
  -- `norm_zeroTerm_parabolic_mul` moves `a` out.
  let blockDet : G E s × G E s × Matrix p p (𝔸 E) × Matrix p p (𝔸 E) → 𝔸 E := fun (g, κ, b, c) ↦
    (fromBlocks (Z * g.adeleMatrix * (P.lAdelic * cᴴ * P.lCoord) * κ.adeleMatrix * P'.kAdelic)
      (Z * g.adeleMatrix * P.kAdelic) (-P.kCoord * κ.adeleMatrix * P'.kAdelic) b).det
  let box : Set (Matrix p p (𝔸 E)) := Set.matrix (Metric.closedBall 0 1 ×ˢ Ô E)
  have h_box : IsCompact box := isCompact_closedBall_prod_integral.matrix
  obtain ⟨R₁, hR₁⟩ := exists_ideleAbs_le_of_isCompact
    ((hK.prod (isCompact_maxCompact.prod (h_box.prod h_box))).image_of_continuous blockDet)
  -- The maximal compact subgroup acts by operators of bounded norm.
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, ∀ k ∈ (maxCompact E s : Set (G E s)) ×ˢ
      (maxCompact E t : Set (G E t)), ‖splitWeil S T k‖ ≤ R₂ :=
    (pairThetaKer ..).exists_norm_le_of_isCompact (isCompact_maxCompact.prod isCompact_maxCompact)
  refine ⟨(√R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂)).toNNReal, fun g hg x u hu f ↦ ?_⟩
  let δx : GL p (𝔸 E) := dyadicDiag (x ·)
  let δu : GL p (𝔸 E) := dyadicDiag (u ·)
  obtain ⟨κ, hκ, a, -, ha, -⟩ := P'.iwasawa (g * P.levi (δx, 1)) (wt := 0)
  -- Multiply `ha` by `Z` to read off `a`, which is the Schur complement of the lower right block.
  have h_schur : a.val = Z * g.adeleMatrix * (P.lAdelic * δx⁻¹.valᴴ * P.lCoord) * κ.adeleMatrix *
    P'.kAdelic +
      Z * g.adeleMatrix * P.kAdelic * δu.val * P.kCoord * κ.adeleMatrix * P'.kAdelic := by
    rw [← Matrix.one_mul a.val, ← hZ, Matrix.mul_assoc, ← ha]
    simp [δx, δu, ← hu, Splitting.levi, add_comm, Matrix.mul_add, Matrix.add_mul,
      eq_zero iAdelic, ← Matrix.mul_assoc]
  have h_mem : (δu.det⁻¹ * a.det).val ∈ blockDet '' K ×ˢ maxCompact E s ×ˢ box ×ˢ box :=
    ⟨(g, κ, δu⁻¹.val, δx⁻¹.val), ⟨hg, hκ, dyadicDiag_inv_mem u, dyadicDiag_inv_mem x⟩,
      by simp [blockDet, h_schur, det_fromBlocks₂₂ .., ← Matrix.mul_assoc]⟩
  have sqrt_a : √(ideleAbs a.det) ≤ (2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁ := by
    rw [← mul_inv_cancel_left δu.det a.det, map_mul, sqrt_mul' _ ideleAbs_nonneg_and_ne_zero.1,
      ideleAbs_det_dyadicDiag_natCast u, sqrt_sq (by positivity)]
    grw [hR₁ _ h_mem]
  -- Clear the normalising factor of `normalisedTorus`, which accounts for `∑ i, x i`.
  have h_norm : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ =
      (((2 ^ Core.numInfPlaces E : ℝ) ^ ∑ i, x i) ^ card m)⁻¹ *
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ := by
    simp [δx, normalisedTorus, rep_apply_apply]
  suffices h_unscaled : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ ≤
      √R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂) * ‖f‖ *
        ((2 ^ Core.numInfPlaces E) ^ ∑ i, u i) ^ card m by
    grw [h_norm, h_unscaled, zpow_natCast_sub_natCast₀ (by positivity), div_pow, ← le_coe_toNNReal]
    exact le_of_eq (by ring)
  calc _ = √(ideleAbs a.det) ^ card m * ‖P'.lagrangian.zeroTerm T (splitWeil S T (κ⁻¹, 1) f)‖ := by
        rw [← norm_zeroTerm_parabolic_mul ha, mul_inv_cancel_right]
    _ ≤ ((2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁) ^ card m *
          (‖P'.lagrangian.zeroTerm T‖ * (R₂ * ‖f‖)) := by
        grw [sqrt_a, le_opNorm, le_opNorm, hR₂ (κ⁻¹, 1) ⟨inv_mem hκ, one_mem _⟩]
    _ = _ := by ring

end New.SiegelWeil

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`New.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`New.SiegelWeil.maximum_principle` applies.
-/

section CuspidalVanishing

open Finset Matrix Real Fintype ComplexOrder New WeilData Space Splitting AutChar HeckeChar
  SiegelWeil.Lagrangian G Complex

/-- For a real `x > 1` and positive `p`, `k`, write `q = x * x`. The product of
`∏ j < k, (1 + q ^ j * x ^ (2 * p))` and `∏ j < 2 * p, (1 + q ^ j * x ^ k)` is less than
`∏ j < 2 * p + k, (1 + q ^ j)`. The first product consists of the middle `k` factors of the last. -/
lemma New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow {x : ℝ} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- The outer factors are compared in pairs, whose exponents have the same sums; the difference of
  -- the two sides of `pair` is `x ^ (2j) (x ^ k - 1) (x ^ (2p + k) - 1)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    linear_combination x ^ (2 * j) *
      mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne') (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  -- Group the outer factors in pairs and set the middle `k` factors aside.
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

section SplitPlace

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {w : FinPlace E}

/-- The weight of the subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` that the Hecke transfer
at `-1` gives on the side of `S`, for `S` of rank `2 * p` and `T` of rank `N = 2 * p + k`. Here
`𝔽_w = ResField w` is the residue field, `w.q` is the norm of `w` and `υ.atUniformizer w` the value
of the splitting character at a uniformiser. For `x ≥ 0`, `qPochhammer q k (-x)` has norm
`∏ j < k, (1 + q ^ j * x)`, and `heckePolyCoeff y U = (-y) ^ dim U * q ^ (dim U choose 2)`. -/
def New.SiegelWeil.transferWeight (p k N : ℕ) (U : Submodule (ResField w) (n → ResField w)) : ℂ :=
  qPochhammer w.q k (-√w.q ^ (2 * p)) *
    heckePolyCoeff (-(w.q ^ k * √w.q ^ (2 * p) / ((υ.atUniformizer w ^ N)⁻¹ * √w.q ^ N))) U

/-- The point of the unitary group `G E s`, supported above the split place `w` (the inverse of the
representative `basicCosetRep U` of `U`, put at `w` by `ofSplitPlace`), by which the summand of the
subspace `U` of `𝔽_w ^ n` in the Hecke operator at `w` translates. -/
def New.SiegelWeil.transferPoint (s : n → ℤˣ) (hw : w.IsSplit)
    (U : Submodule (ResField w) (n → ResField w)) : G E s :=
  (1, ofSplitPlace hw (basicCosetRep U)⁻¹)

/-- The Hecke transfer at `-1`. Let `S` have rank `2 * p` and `T` rank `2 * p + k`, let `f` be
fixed by the projection on the vacua at the split place `w` of norm `q = w.q`, and let `Λ` be a
functional invariant under the group of `T`. Then, in norm, `Λ (splitWeil S T (g, 1) f)` times
`qPochhammer q (card m) (-1) = ∏ l < card m, (1 + q ^ l)` is the sum, over the subspaces `U` of
`𝔽_w ^ n`, of the values of `Λ` at the translates by the points `transferPoint s hw U`, with the
weights `transferWeight p k (card m) U`. -/
lemma New.SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum {p k : ℕ}
    (hn : Fintype.card n = 2 * p) (hk : Fintype.card m = 2 * p + k) (hw : w.IsSplit)
    {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn {w} f = f) {Λ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hΛ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), Λ (splitWeil S T (1, h) f) = Λ f) (g : G E s) :
    ‖qPochhammer w.q (Fintype.card m) (-1)‖ * ‖Λ (splitWeil S T (g, 1) f)‖ =
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        Λ (splitWeil S T (g * transferPoint s hw U, 1) f)‖ := by
  -- Apply the transfer to the matrix coefficients `g ↦ Λ (ω(g, 1) f)`. The group of `S` acts on
  -- them by right translation, and that of `T` trivially.
  let coeff : 𝒮 (S.hom T) →ₗ[ℂ] G E s → ℂ := .pi fun g ↦ (Λ ∘L splitWeil S T (g, 1)).toLinearMap
  have equivariant (x : Gf E n) (h : Gf E m) :
      coeff (pairWeil S T (upsilonU1 ^ p) 1 ((1, x), 1, h) f) = finRightRep E s x (coeff f) := by
    funext g
    simpa [coeff, splitWeil, hn, rep_apply_apply] using hΛ (1, h) (splitWeil S T (g * (1, x), 1) f)
  obtain ⟨h_sph, -, h_hecke⟩ :=
    hecke_transfer_of_equivariant (hk.trans (by rw [hn]))
      ((hasWeight_upsilonU1_pow p).charUnramifiedAt rfl rfl)
      (HasWeight.one.charUnramifiedAt rfl rfl) hw hf coeff (finRightRep E s) 1 equivariant
  have h_source : (upsilonU1 ^ p).frobValue n w = (√w.q : ℂ) ^ (2 * p) := by
    simp [frobValue, AutChar.spaceChar, ← pow_mul, atUniformizer, finPart, hn, -map_inv]
  have h_target : frobValue (1 : AutChar E) m w =
      (υ.atUniformizer w ^ Fintype.card m : ℂ)⁻¹ * (√w.q : ℂ) ^ Fintype.card m := by
    simp [frobValue, AutChar.spaceChar, atUniformizer, finPart, -map_inv]
  -- On the left the Hecke polynomial is a scalar, on the right it is a sum over `U`.
  have h_norm := congrArg (‖· g‖) (h_hecke (-1))
  rw [(heckePolyOp_eq_sum hw h_sph _).2, h_source, h_target] at h_norm
  -- The remaining `simpa` evaluates the trivial action of the group of `T` and `coeff` at `g`.
  simpa [coeff, transferWeight, transferPoint, (hasHeckePolynomial_qPochhammer ..).2, mul_sum,
    ← mul_assoc] using h_norm

/-- For `x ≥ 0`, the norm of `qPochhammer q k (-x)` is `∏ j < k, (1 + q ^ j * x)`. -/
lemma New.SiegelWeil.norm_qPochhammer_neg (q k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖qPochhammer q k (-x)‖ = ∏ j ∈ range k, (1 + (q : ℝ) ^ j * x) := by
  rw [← Real.norm_of_nonneg (prod_nonneg fun j _ ↦ by positivity), ← norm_real]
  simp

omit [Fintype n] [DecidableEq n] in
/-- The norm of the weight of `U` for `N = 2 * p + k`: with `x = √q`, `q = w.q` the norm of `w`, it
is `∏ j < k, (1 + q ^ j * x ^ (2 * p))` times `(x ^ k) ^ dim U * q ^ (dim U choose 2)`. -/
lemma New.SiegelWeil.norm_transferWeight (p k : ℕ) (U : Submodule (ResField w) (n → ResField w)) :
    ‖transferWeight p k (2 * p + k) U‖ =
      (∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p))) *
        ((√w.q ^ k) ^ Module.finrank (ResField w) U *
          (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2) := by
  have h_hecke : ‖qPochhammer w.q k (-√w.q ^ (2 * p))‖ =
      ∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p)) := by
    simpa using norm_qPochhammer_neg w.q k (x := √w.q ^ (2 * p)) (by positivity)
  have hq_pos : 0 < √(w.q : ℝ) := zero_lt_one.trans (by simp [lt_sqrt])
  have h_ratio : (w.q : ℝ) ^ k * √w.q ^ (2 * p) / √w.q ^ (2 * p + k) = √w.q ^ k := by
    nth_rw 1 [← Real.mul_self_sqrt w.q.cast_nonneg]
    field_simp
    ring
  rw [transferWeight, norm_mul, h_hecke, ← h_ratio]
  simp [heckePolyCoeff, card_ResField, abs_of_pos hq_pos,
    show ‖υ.atUniformizer w‖ = 1 from Circle.norm_coe _]

omit [DecidableEq n] in
/-- If `card n = 2 * p`, `p` and `k` are positive and `N = 2 * p + k`, the total weight
`∑ U, ‖transferWeight p k N U‖` is less than `‖qPochhammer w.q N (-1)‖ = ∏ l < N, (1 + q ^ l)`,
where `q = w.q` is the norm of the place `w`. -/
lemma New.SiegelWeil.sum_norm_transferWeight_lt {p k N : ℕ} (hn : Fintype.card n = 2 * p)
    (hN : N = 2 * p + k) (hp : 0 < p) (hk : 0 < k) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k N U‖ <
      ‖qPochhammer w.q N (-1)‖ := by
  -- The total weight is a product, by the `q`-binomial theorem, and so is the right side.
  -- With `x = √q` this is `prod_mul_prod_lt_prod_one_add_pow`.
  have binomial : ∑ U : Submodule (ResField w) (n → ResField w),
      (√w.q ^ k) ^ Module.finrank (ResField w) U *
        (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2 =
      ∏ j ∈ range (2 * p), (1 + (w.q : ℝ) ^ j * √w.q ^ k) := by
    simpa [← Complex.ofReal_inj, heckePolyCoeff, hn, card_ResField] using
      q_binomial_submodule n (ResField w) ⊤ (-√w.q ^ k)
  have h_right : ‖qPochhammer w.q (2 * p + k) (-1)‖ =
      ∏ j ∈ range (2 * p + k), (1 + (w.q : ℝ) ^ j) := by
    simpa using norm_qPochhammer_neg w.q (2 * p + k) zero_le_one
  have hq : 1 < √(w.q : ℝ) := by simp [lt_sqrt]
  simp only [hN, norm_transferWeight, ← mul_sum, binomial, h_right]
  simpa only [Real.mul_self_sqrt w.q.cast_nonneg] using prod_mul_prod_lt_prod_one_add_pow hq hp hk

/-- Let `D` split `V` over a space `V₀` of rank zero, let `A` be a set of finite places disjoint
from its conjugate, `g` in the group of `V` and `f` in `𝒮 V`. As `Ψ` runs over the nonnegative
Schwartz–Bruhat functions above `A`, the zero terms of `V.ω g (V.schrodingerOp A Ψ f)` are
nonnegative real multiples of one vector `v`. Here `V.ω` is the Weil representation, and
`V.schrodingerOp A Ψ` is the combination of Heisenberg operators on `𝒮 V` whose counterpart in the
Schrödinger model is `Ψ`. -/
lemma New.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul {n₀ q : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] [Fintype q] [DecidableEq q] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ q) {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (g : G E s) (f : 𝒮 V) :
    ∃ v : 𝒮 V₀, ∀ (Ψ : (n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ], 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ D.zeroTerm (V.ω g (V.schrodingerOp A Ψ f)) = (r : ℂ) • v := by
  -- Write `g = g₀ h` with `g₀` adapted to `D`. The element `h` moves `Ψ` and replaces `f` by a
  -- vector `u` independent of `Ψ`; the zero term after `g₀` integrates the moved function.
  obtain ⟨g₀, hg₀, -⟩ := D.exists_isAdapted_and_frame_eq 1
  obtain ⟨h, rfl⟩ : ∃ h : G E s, g₀ * h = g := ⟨_, mul_inv_cancel_left g₀ g⟩
  let u : 𝒮 V := V.ω h (V.schrodingerOp A (fun x : n → 𝔸f E ↦ boxIndicator n A (h.2 *ᵥ x)) f)
  refine ⟨V₀.schrodingerOp A 1 (D.zeroTerm (V.ω g₀ (V.projOn A u))), fun Ψ _ hΨ ↦ ?_⟩
  let Φ (x : n → 𝔸f E) : ℂ := Ψ (↑h.2⁻¹ *ᵥ x)
  have h_zero : D.zeroTerm (V.ω g₀ (V.schrodingerOp A Φ u)) =
      V₀.schrodingerOp A (D.sliceDatum A g₀ 1 Φ 0) (D.zeroTerm (V.ω g₀ (V.projOn A u))) := by
    simpa [slice_zero] using
      hg₀.omega_schrodingerOp_of_isMixedLaw isMixedLaw_slice 0 u hA (IsSchwartzBruhat.comp_mulVec _)
  -- The function `sliceDatum` lives on a point, and its value is the integral of `Φ ≥ 0`.
  let I : ℂ := D.sliceDatum A g₀ 1 Φ 0 0
  have hI : 0 ≤ I := MeasureTheory.integral_nonneg fun b ↦ by simpa using hΨ _
  have h_slice : D.sliceDatum A g₀ 1 Φ 0 = (‖I‖ : ℂ) • (1 : (n₀ → 𝔸f E) → ℂ) := by
    funext y
    simp [Subsingleton.elim y 0, ← eq_coe_norm_of_nonneg hI, I]
  refine ⟨‖I‖, norm_nonneg I, ?_⟩
  rw [← rep_apply_apply, (V.omega_schrodingerOp hA h f).2, h_zero, h_slice, map_smul,
    _root_.smul_apply]

/-- Let `w` be a split place (one that differs from its conjugate), `L` a Lagrangian of `S`, and `g`
in the group of `S`, which acts by the Weil representation `splitWeil S T (·, 1)`. For a subspace
`U` of `𝔽_w ^ n`, `transferPoint s hw U` is the element of the group of `S`, supported above `w`, by
which the summand of `U` in the Hecke operator at `w` translates. The zero terms along `L` of the
vacuum translated by `g * transferPoint s hw U`, multiplied by
`(υ.atUniformizer w ^ card m) ^ dim U`, are nonnegative real multiples of one complex number `v`.
Here the zero term is the mean of `θ (ϱ z f)` over maps `z : S → T` vanishing on `L`, adelic modulo
rational, and `υ.atUniformizer w` is the value of the splitting character at a uniformiser of
`w`. -/
lemma New.SiegelWeil.exists_zeroTerm_transferPoint_eq (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∃ (v : ℂ) (r : Submodule (ResField w) (n → ResField w) → ℝ),
      ∀ U : Submodule (ResField w) (n → ResField w), 0 ≤ r U ∧
        (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
          L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
        r U * v := by
  -- The vacuum is fixed by `schrodingerOp {w} boxIndicator`. The point of `U` moves that function
  -- and gives a character, whose unitary part cancels the power of `υ.atUniformizer w`; then
  -- `exists_zeroTerm_omega_schrodingerOp_eq_smul` applies.
  have h_disj : Set.IsConjDisjoint {w} := by simp [hw]
  obtain ⟨⟨d, P⟩, rfl : P.lagrangian = L⟩ := L.completeSplitting
  obtain ⟨v, hv⟩ : ∃ v : 𝒮 ((stdSpace E Empty).hom T),
      ∀ (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat {w} Ψ], 0 ≤ Ψ → ∃ r : ℝ, 0 ≤ r ∧
        (P.homSource T).zeroTerm ((S.hom T).ω (G.onHom (g, 1))
          ((S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)))) = (r : ℂ) • v :=
    exists_zeroTerm_omega_schrodingerOp_eq_smul (P.homSource T) h_disj _ _
  suffices h_term : ∀ U : Submodule (ResField w) (n → ResField w), ∃ r : ℝ, 0 ≤ r ∧
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
        P.lagrangian.zeroTerm T
          (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) = r * θ _ v from
    ⟨θ _ v, Classical.skolem.1 h_term⟩
  intro U
  -- The image of the point of `U` in the group of `Hom(S, T)` is a finite element `κ` above `w`.
  let κ : Gf E (m × n) := (G.onHom (transferPoint s hw U, (1 : G E t))).2
  let δ : (𝔸 E)ˣ := detOn {w} κ.val
  have hκ : G.onHom (transferPoint s hw U, (1 : G E t)) = (1, κ) := onHom_fin _ 1
  have hκ_supp : κ ∈ Gf.supportedOn (m × n) {w} := by simp [κ, transferPoint]
  let Ψ (x : m × n → 𝔸f E) : ℂ := boxIndicator (m × n) {w} (↑κ⁻¹ *ᵥ x)
  have h_vac : (S.hom T).ω (1, κ) (vacElem (S.hom T)) =
      starRingEnd ℂ (chiAdelic δ) • (S.hom T).schrodingerOp {w} Ψ (vacElem (S.hom T)) := by
    rw [← (S.hom T).omega_schrodingerOp_of_mem_supportedOn h_disj hκ_supp,
      schrodingerOp_boxIndicator h_disj, projOn_vacElem]
  obtain ⟨ρ, hρ, h_term⟩ := hv Ψ fun x ↦ by simp [Ψ, boxIndicator, ite_nonneg]
  have h_char : pairChar (1 * upsilonU1 ^ (Fintype.card n / 2)) 1
      (g * transferPoint s hw U, (1 : G E t)) = 1 := by simp [pairChar]
  have cancel : (υ.val δ : ℂ) =
      (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    -- `υ` is unramified at `w`, and the determinant of `basicCosetRep U` has order `dim U`.
    obtain ⟨⟨-, h_order⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq U
    simp [δ, κ, transferPoint, ← coe_singleton, detOn_eq_prod, det_kronecker, h_order,
      (charUnramifiedAt_upsilon _).apply_locFullIdele, atUniformizer, finPart, _root_.zpow_mul]
  have h_chi : (υ.val δ : ℂ) * starRingEnd ℂ (chiAdelic δ) = (√(ideleAbs δ))⁻¹ := by
    simp [chiAdelic, ← Circle.coe_inv_eq_conj]
  refine ⟨(√(ideleAbs δ))⁻¹ * ρ, by positivity, ?_⟩
  have h_translate : splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)) =
      (S.hom T).ω (G.onHom (g, 1)) ((S.hom T).ω (1, κ) (vacElem (S.hom T))) := by
    rw [pairWeil_apply, h_char, one_smul, ← Prod.mk_one_mul_mk_one, map_mul, ← rep_apply_apply, hκ]
  calc _ = (υ.val δ : ℂ) * (starRingEnd ℂ (chiAdelic δ) * (ρ * θ _ v)) := by
        simp only [cancel, zeroTerm_lagrangian_eq_theta, h_translate, h_vac, map_smul, h_term,
          smul_eq_mul]
    _ = _ := by rw [← mul_assoc, h_chi, ofReal_mul, ofReal_inv, mul_assoc]

/-- For the zero term along a Lagrangian `L` of `S` and the vacuum vector `vacElem` translated by
`g`, all summands of the Hecke operator at a split place `w` (weights `transferWeight`, points
`transferPoint`, indexed by the subspaces `U` of `𝔽_w ^ n`) have the same phase: the sum of their
norms is at most the norm of their sum. -/
lemma New.SiegelWeil.sum_norm_mul_norm_zeroTerm_le (p k : ℕ) (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k (Fintype.card m) U‖ *
        ‖L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ ≤
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ := by
  -- For every `U` the zero term, times a power of the phase `υ.atUniformizer w`, is `r U * v` with
  -- `r U ≥ 0`.
  obtain ⟨v, r, hr⟩ := exists_zeroTerm_transferPoint_eq (T := T) hw L g
  -- The weight of `U` is a constant `c`, times a real number `a U ≥ 0`, times the phase in `hr`.
  let c : ℂ := qPochhammer w.q k (-√w.q ^ (2 * p))
  let a (U : Submodule (ResField w) (n → ResField w)) : ℝ :=
    (w.q ^ k * √w.q ^ (2 * p) / √w.q ^ Fintype.card m) ^ Module.finrank (ResField w) U *
      Nat.card (ResField w) ^ (Module.finrank (ResField w) U).choose 2
  have weight (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U =
        c * a U * (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U := by
    simp only [transferWeight, heckePolyCoeff, a, c, neg_neg, div_eq_mul_inv, mul_inv, inv_inv]
    push_cast
    ring
  -- So each summand is a nonnegative real multiple of `c * v`.
  have nonneg (U : Submodule (ResField w) (n → ResField w)) : 0 ≤ a U * r U :=
    mul_nonneg (by positivity) (hr U).1
  have summand (U : Submodule (ResField w) (n → ResField w)) :
      transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
      (a U * r U : ℝ) * (c * v) := by
    linear_combination (norm := (push_cast [weight]; ring)) c * a U * (hr U).2
  simp only [← norm_mul, summand, ← sum_mul, ← ofReal_sum]
  simp only [norm_mul, norm_real, Real.norm_of_nonneg (nonneg _), ← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_norm_self _) (by positivity)

end SplitPlace

/-- Let `S` have rank `2 * p > 0` and `T` rank greater than `2 * p`, and let `ℓ` be a continuous
functional on the function space of `Hom(S, T)` that is invariant under the group of `T` acting by
`ω(1, h)`, where `ω = splitWeil S T`. Suppose that for every `f` the zero terms along the
Lagrangians `L` of `S` are summable over `L`; the zero term sends `f` to the mean of `θ (ϱ z f)`
over the maps `z : S → T` vanishing on `L`, adelic modulo rational. Suppose also that for every `f`
the function `g ↦ ‖ℓ (ω(g, 1) f)‖ - ∑ L, ‖zero term along L of ω(g, 1) vacElem‖` on the group of `S`
is bounded above, with `vacElem` the vacuum vector; then `ℓ f = 0` for every `f`. -/
lemma New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm {E n m : Type} {p : ℕ} [Field E] [CMType E]
    {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {S : Space E n s} {T : Space E m t} [Nonempty n]
    (hn : Fintype.card n = 2 * p) (hm : 2 * p < Fintype.card m) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (1, h) f) = ℓ f)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_bound : ∀ f : 𝒮 (S.hom T), BddAbove (Set.range fun g : G E s ↦
      ‖ℓ (splitWeil S T (g, 1) f)‖ -
        ∑' L : Lagrangian S, ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖))
    {f : 𝒮 (S.hom T)} : ℓ f = 0 := by
  -- It is enough to kill the vectors `φ` of `map_eq_zero_of_map_integrated_eq_zero`, given by a
  -- polynomial `P` and a finite adelic vector `z`. Take a split place `w` with `z` integral at `w`
  -- and at `star w`, and apply the maximum principle to the Hecke operator at `w`.
  refine map_eq_zero_of_map_integrated_eq_zero _ (projOn_empty ..) fun P (z : m × n → 𝔸f E) _ ↦ ?_
  set φ : 𝒮 (S.hom T) :=
    (S.hom T).integrated (Fock.polyVector _ P) ((S.hom T).finHeisenbergOp z (vacElem _))
  by_contra h_ne : ℓ φ ≠ 0
  obtain ⟨k, hk_pos, hk⟩ : ∃ k > 0, card m = 2 * p + k := lt_iff_exists_add.1 hm
  have hp : 0 < p := by simpa using card_pos.trans_eq hn
  -- Infinitely many places have prime norm, hence are split; `z` is integral at almost all places.
  obtain ⟨w, hw, hz⟩ : ∃ w : FinPlace E, w.IsSplit ∧ ∀ i : m × n,
      z i w ∈ w.adicCompletionIntegers E ∧ z i (star w) ∈ (star w).adicCompletionIntegers E := by
    have split : ∃ᶠ w : FinPlace E in Filter.cofinite, w.IsSplit :=
      frequently_prime_q.mono fun _ ↦ isSplit_of_q_prime
    have integral (i : m × n) :
        ∀ᶠ w : FinPlace E in Filter.cofinite, z i w ∈ w.adicCompletionIntegers E := (z i).2
    exact (split.and_eventually (Filter.eventually_all.2 fun i ↦ (integral i).and
      (star_injective.tendsto_cofinite.eventually (integral i)))).exists
  have hφ : (S.hom T).projOn {w} φ = φ := by
    rw [projOn_integrated, projOn_finHeisenbergOp_vacElem, ite_eq_left]
    simpa [mem_integralBox, idem_mul_mem_Ô, star_eq_iff_star_eq,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hz
  let γ : Submodule (ResField w) (n → ResField w) → G E s := transferPoint s hw
  let c : Submodule (ResField w) (n → ResField w) → ℂ := transferWeight p k (card m)
  -- The sum `σ` of the norms of the zero terms of the vacuum is a supersolution, term by term.
  let σ (g : G E s) : ℝ :=
    ∑' L : Lagrangian S, ‖L.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖
  have super (g : G E s) :
      ∑ U, ‖c U‖ * σ (g * γ U) ≤ ‖qPochhammer w.q (card m) (-1)‖ * σ g := by
    refine hasSum_le (fun L ↦ ?_) (hasSum_sum fun U _ ↦ (h_summable _).norm.hasSum.mul_left _)
      ((h_summable _).norm.hasSum.mul_left _)
    have invariant (h : G E t) (f : 𝒮 (S.hom T)) :
        L.zeroTerm T (splitWeil S T (1, h) f) = L.zeroTerm T f := by
      simp [Lagrangian.zeroTerm, mixedValue_splitWeil]
    exact (sum_norm_mul_norm_zeroTerm_le p k hw L g).trans_eq
      (norm_qPochhammer_mul_norm_eq_norm_sum hn hk hw (projOn_vacElem _) invariant g).symm
  -- The maximum principle bounds `ℓ` by `σ` on the translates of each `f` that is vacuum at `w`.
  have h_le {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn {w} f = f) (g : G E s) :
      ‖ℓ (splitWeil S T (g, 1) f)‖ - σ g ≤ 0 := by
    refine maximum_principle (h_bound f) c (fun g U ↦ g * γ U)
      (sum_norm_transferWeight_lt hn hk hp hk_pos) (fun g ↦ ?_) g
    have sub := (norm_qPochhammer_mul_norm_eq_norm_sum hn hk hw hf hℓ g).trans_le
      (norm_sum_le_of_le _ fun U _ ↦ norm_mul_le (c U) (ℓ (splitWeil S T (g * γ U, 1) f)))
    simpa only [mul_sub, sum_sub_distrib] using sub_le_sub sub (super g)
  -- If `ℓ φ ≠ 0`, a large multiple of `φ` violates this bound at `g = 1`.
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ (σ 1)
  have h_large : ‖ℓ (splitWeil S T (1, 1) ((a / ℓ φ) • φ))‖ - σ 1 ≤ 0 := h_le (by simp [hφ]) 1
  rw [hℓ 1, map_smul, smul_eq_mul, div_mul_cancel₀ _ h_ne] at h_large
  linarith

end CuspidalVanishing

end

end GrhPort4

-- Lib.SiegelWeil.SingularForms.CentreCoefficients
section GrhPort5

/-!
# Fourier coefficients along the centre of a unipotent radical and their partial means

This file studies the Fourier coefficients `New.Space.Splitting.centreCoeff` of a continuous
function f on the adelic unitary group of W that is left invariant under the rational points. The
coefficients are taken along the centre of the unipotent radical of the stabiliser of an isotropic
frame. The splitting `A` splits off a hyperbolic plane with isotropic vectors u, u', `B` splits off
a frame of p vectors from its complement, and `D` splits off the image k of that frame in W. The
shifts n₊(a), n₋(b) move u and u' along k. The file studies the partial mean f⁺ of the coefficient
along `D` at a p×p matrix T over the shifts n₋(b), and the function φ⁺_g(a) = f⁺(n₊(a) g).
Exchanging u and u' gives f⁻ and φ⁻_g; the functions φ⁺_g and φ⁻_g behave like a function and its
Fourier transform. The file also defines equivariant lifts of local data and representability at the
infinite places for comparing theta integrals.

## Main definitions and results

* `New.Exchange.IsEquivariantLift`: a linear map from local data at `𝔠.ramifiedPlaces` to functions
  on the unitary group of `X`, sending a given submodule of Schwartz–Bruhat functions to automorphic
  functions.
* `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`,
  `New.Space.Splitting.shiftedMean`: the shifts n₊(a), the partial mean f⁺ and the function φ⁺_g.
* `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
  `New.Space.Splitting.shiftedMean_symm_eq_smul`: for det T ≠ 0, a relation φ⁺_{g'} = c φ⁺_g passes
  to the coefficients along `D` at the points n₋(b) n₊(a) g and to φ⁻.
* `New.Space.Splitting.partialMean_radicalElement_mul`: singularity. Let f⁺ be invariant under the
  shears at a nonempty set of finite places (`New.Space.Splitting.ShearInvariant`) at all points
  that fix e·k for an adele e (`New.Space.Splitting.frameStabilizer`). Then f⁺(h g) = f⁺(g) for h in
  the adelic radical of the stabiliser of the line of u, whenever g and h g fix e·k. The proof
  compares f⁺ with `New.Space.Splitting.borderedCentreCoeff`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; `W.Γ` is the group of rational points
  x⁻¹ U(J)(E) x in the adelic unitary group `New.G`.
* `New.Space.Splitting`: a decomposition W = (lE^p ⊕ kE^p) ⊥ iW₀ with dual isotropic frames l, k.
* `New.Space.Splitting.radicalCentre`: z(M) = 1 + k(M − M*)k*ε (ε the standard form), an element of
  the centre of the unipotent radical of the stabiliser of the frame k.
* `New.Exchange.SplitTameChar`: a character of [U(1)] of a given weight, positive at every infinite
  place, with tame part non-trivial exactly on a non-empty finite set S of places disjoint from its
  conjugate.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
-/

/-!
## Laws of the Fourier coefficients along the centre of the radical

In this section `H` is the splitting and `D` the function.
-/

namespace New.Space.Splitting

open Matrix Exchange MeasureTheory QuotientAddGroup IsDualFamily

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n p n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype n₀]
  [DecidableEq n₀] {s : n → ℤˣ}

/-- D is a continuous function on the adelic unitary group of W that is left invariant under the
rational points. -/
def _root_.New.Exchange.IsAutFunction (W : Space E n s) (D : G E s → ℂ) : Prop :=
  Continuous D ∧ W.Γ.FixesLeft D

variable {W : Space E n s} {D : G E s → ℂ} {s₀ : n₀ → ℤˣ} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-- If D is continuous and left invariant under the rational points, then M ↦ D (z(M) g) is
continuous and periodic under rational matrices, z(M) being the element `H.radicalCentre M` of the
centre of the radical. -/
lemma isContPeriodic_radicalCentre (hD : IsAutFunction W D) (g : G E s) :
    IsContPeriodic (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦ D (H.radicalCentre M * g) := by
  refine ⟨hD.1.comp (by fun_prop), fun γ hγ M ↦ ?_⟩
  simp [AddChar.map_add_eq_mul, mul_assoc, hD.2 (H.radicalCentre γ) (by simp [hγ])]

/-- Let D and D' be continuous and left invariant under the rational points. The coefficient at T
of D(· Y) − c D' at the point g is that of D at g Y minus c times that of D' at g. -/
lemma centreCoeff_mul_right_sub_smul {D' : G E s → ℂ} (hD : IsAutFunction W D)
    (hD' : IsAutFunction W D') (c : ℂ) (Y : G E s) (T : Matrix p p E) (g : G E s) :
    H.centreCoeff T ((fun x : G E s ↦ D (x * Y)) - c • D') g =
      H.centreCoeff T D (g * Y) - c * H.centreCoeff T D' g := by
  -- the mean is linear, both integrands being periodic and continuous, hence integrable
  simp only [centreCoeff, Pi.sub_apply, mul_assoc, Pi.smul_apply, smul_eq_mul, mul_sub,
    mul_left_comm _ c, ← quotMean_const_mul]
  exact integral_sub
    (isContPeriodic_mul (H.isContPeriodic_radicalCentre hD (g * Y)) T).integrable_out
    ((isContPeriodic_mul (H.isContPeriodic_radicalCentre hD' g) T).integrable_out.const_mul c)

/-- The coefficient at T is additive on functions that are continuous and left invariant under the
rational points. -/
lemma centreCoeff_add {D' : G E s → ℂ} (hD : IsAutFunction W D) (hD' : IsAutFunction W D')
    (T : Matrix p p E) (g : G E s) :
    H.centreCoeff T (D + D') g = H.centreCoeff T D g + H.centreCoeff T D' g := by
  simpa using H.centreCoeff_mul_right_sub_smul hD hD' (-1) 1 T g

variable (hD : IsAutFunction W D) {T : Matrix p p E}
include hD

/-- For D continuous and left invariant under the rational points, its Fourier coefficient at T
along the centre of the radical, the mean of ψ(tr TM) D(z(M) g) over M modulo rational matrices, is
a continuous function of g. -/
@[fun_prop]
lemma continuous_centreCoeff : Continuous (H.centreCoeff T D) := by
  -- The mean is an integral over a compact quotient, so it is enough that the integrand is jointly
  -- continuous; this can be tested before passing to the quotient.
  unfold centreCoeff quotMean
  refine (continuous_parametric_integral_of_continuous
    ((isQuotientMap_mk _).continuous_lift_prod_right ?_) isCompact_univ).congr
      fun _ ↦ setIntegral_univ
  -- by periodicity the choice of coset representatives does not matter
  simp only [Function.uncurry_apply_pair,
    (isContPeriodic_mul (H.isContPeriodic_radicalCentre hD _) T).apply_out_mk]
  exact (continuous_stdAddChar.subtype_val.comp (by fun_prop)).mul (hD.1.comp (by fun_prop))

/-- For D continuous and left invariant under the rational points, left translation by
z(M) = `H.radicalCentre M` divides the coefficient at T by ψ(tr TM), ψ the standard additive
character. -/
lemma centreCoeff_radicalCentre_mul (M : Matrix p p (𝔸 E)) (g : G E s) :
    stdAddChar E (T.map toAdele * M).trace * H.centreCoeff T D (H.radicalCentre M * g) =
      H.centreCoeff T D g := by
  have h_translate : H.centreCoeff T D (H.radicalCentre M * g) =
      quotMean (ratMatrices E p p) fun N : Matrix p p (𝔸 E) ↦
        stdAddChar E (T.map toAdele * N).trace * D (H.radicalCentre (N + M) * g) := by
    simp [centreCoeff, AddChar.map_add_eq_mul, mul_assoc]
  rw [h_translate]
  exact mul_quotMean_translate (H.isContPeriodic_radicalCentre hD g) T M

/-- For D continuous and left invariant under the rational points, a rational point γ that acts on
the isotropic frame k of H through the rational matrix c (γ k = k c) carries the coefficient at T to
the coefficient at cᴴ T c. -/
lemma centreCoeff_rat_mul (T : Matrix p p E) {γ : G E s} (hγ : γ ∈ W.Γ) (c : Matrix p p E)
    (h_frame : H.ActsOnFrame γ (c.map toAdele)) (g : G E s) :
    H.centreCoeff T D (γ * g) = H.centreCoeff (cᴴ * T * c) D g := by
  obtain ⟨a, ha⟩ : IsUnit (c.map toAdele) := h_frame.isUnit
  -- The substitution M ↦ a M aᴴ is onto and keeps rational matrices, so it keeps the mean.
  let φ : Matrix p p (𝔸 E) →+ Matrix p p (𝔸 E) := .comp (.mulLeft ↑a) (.mulRight aᴴ)
  have hrat : ∀ M ∈ ratMatrices E p p, φ M ∈ ratMatrices E p p := by
    rintro M ⟨N, rfl⟩
    exact ⟨c * (N * cᴴ), by simp [φ, ha, Matrix.map_mul]⟩
  have hsurj : Function.Surjective φ := fun M ↦ ⟨(a⁻¹).val * M * aᴴ⁻¹, by simp [φ, mul_assoc]⟩
  -- Move γ to the left (z(a M aᴴ) γ = γ z(M)), absorb it in D, and cycle the trace.
  have h_move (M : Matrix p p (𝔸 E)) :
      D (H.radicalCentre (φ M) * (γ * g)) = D (H.radicalCentre M * g) := by
    simp [φ, ha, ← mul_assoc, H.mul_radicalCentre h_frame, ← hD.2 γ hγ (H.radicalCentre M * g)]
  have h_trace (M : Matrix p p (𝔸 E)) :
      (T.map toAdele * φ M).trace = ((cᴴ * T * c).map toAdele * M).trace := by
    simp [φ, ha, Matrix.map_mul, Matrix.mul_assoc, (cᴴ.map toAdele).trace_mul_comm]
  rw [centreCoeff, ← quotMean_comp _ φ
    (isContPeriodic_mul (H.isContPeriodic_radicalCentre hD (γ * g)) T) hrat hsurj
    ((continuous_const_mul _).comp (continuous_mul_const _))]
  simp [centreCoeff, h_move, h_trace]

/-- For D continuous and left invariant under the rational points, a rational point that fixes the
isotropic frame of H does not change the coefficient at T. -/
lemma centreCoeff_rat_mul_of_actsOnFrame_one {γ : G E s} (hγ : γ ∈ W.Γ)
    (h_frame : H.ActsOnFrame γ 1) (g : G E s) :
    H.centreCoeff T D (γ * g) = H.centreCoeff T D g := by
  simpa using H.centreCoeff_rat_mul hD T hγ 1 (by simpa using h_frame) g

end New.Space.Splitting

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Exchange

open Matrix NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n b m : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

/-- The ring map sending an adele to its components at the ramified places S of 𝔠. -/
noncomputable def componentsAt : (InfinitePlace E → ℂ) × 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
  (evalPlaces 𝔠.ramifiedPlaces).comp (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E) : 𝔸 E →+* 𝔸f E)

/-- The homomorphism G_f → GL_n(∏_{w∈P} E_w) sending an element to its components at P. -/
noncomputable def _root_.New.atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E]
    (P : Finset (FinPlace E)) : Gf E n →* GL n (LocProd P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype

/-- Let X be a hermitian space with index type m, let S = `𝔠.ramifiedPlaces` be the ramified places
of the character 𝔠, and let M be a space of functions of m × b matrices over the completions at S. A
linear map 𝒟 from such functions to functions on U(X) is an equivariant lift on M if M consists of
locally constant functions with compact support in the left invertible matrices, and on M the map 𝒟
has automorphic values, is equivariant at S up to a character of the determinant, and has values
right invariant under the elements of `stdLevel` with component 1 at S. -/
structure IsEquivariantLift (X : Space E m r)
  (M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ))
    (𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ) : Prop where
  /-- The data in `M` are locally constant, with compact support in the left invertible matrices. -/
  le_schwartzBruhat : M ≤ schwartzBruhat {w : Matrix m b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv w}
  /-- `𝒟 Ψ` is continuous and left invariant under the rational points of `U(X)`. -/
  isAutFunction {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) : IsAutFunction X (𝒟 Ψ)
  /-- For `g` supported on `S ∪ S̄`, the translate `Φ y = Ψ (g_S y)` lies in `M`, and `𝒟 Φ`,
  translated on the right by `g`, is `𝒟 Ψ` divided by `(υ |·|^(1/2)) (det g_S) ^ card b`. -/
  map_translate {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) (g : Gf E m)
      (hg : g ∈ Gf.supportedOn m 𝔠.ramifiedPlaces) :
    let Φ (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
      Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)
    Φ ∈ M ∧ ∀ x : G E r, 𝒟 Φ (x * (1, g)) =
      𝒟 Ψ x / localChar 𝔠.ramifiedPlaces WeilData.υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^
        Fintype.card b
  /-- `𝒟 Ψ` is right invariant under the elements of `stdLevel` that are `1` at `S`. -/
  invariant_off (Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΨ : Ψ ∈ M) (k : Gf E m)
      (hk : k ∈ stdLevel E m ⊓ Gf.trivialOn m 𝔠.ramifiedPlaces) (x : G E r) :
        𝒟 Ψ (x * (1, k)) = 𝒟 Ψ x

section

variable {E : Type} [Field E] [NumberField E] (x : Matrix n b (𝔸 E))

/-- The complex matrix of components of the adelic matrix x at the infinite place v. -/
abbrev atRealPlace (v : InfinitePlace E) : Matrix n b ℂ := x.map fun a ↦ a.1 v

/-- An adelic b × b matrix T is represented by the signs t if at every infinite place its component
has the form cᴴ diag(t) c for some complex matrix c. -/
def RepresentedBy (t : b → ℤˣ) (T : Matrix b b (𝔸 E)) : Prop :=
  ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ, cᴴ * signMatrix t * c = atRealPlace T v

end

omit [WeilData E] [Fintype b] [DecidableEq b] in
/-- For an adelic matrix x and an infinite place v with component x_v (`atRealPlace x v`), the Gram
matrix x_vᴴ diag(s) x_v is the component at v of xᴴ ε x, where ε = `stdForm E s` is the standard
form with signs s. -/
lemma gram_atRealPlace (v : InfinitePlace E) :
    (atRealPlace x v)ᴴ * signMatrix s * atRealPlace x v = atRealPlace (xᴴ * stdForm E s * x) v := by
  ext i j
  simp [Matrix.mul_apply, stdForm, signMatrix, diagonal, Prod.fst_sum]

end New.Exchange

namespace New.Space.Splitting

/-!
## Coordinates of opposite and composite splittings

A splitting `H : W.Splitting W₂ p` consists of dual isotropic frames `k`, `l` of p vectors and an
embedding of the orthogonal complement `W₂`. Below, `A : W.Splitting W₀ Unit` splits off one line,
`B : W₀.Splitting W₂ p` splits `W₀`, and `A.comp B` is the splitting of `W` whose frame is the line
of `A` followed by the frame of `B`.
-/

section CompositeSplitting

open Matrix

variable {E n n₂ p : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₂ : n₂ → ℤˣ}
  {W : Space E n s} {W₂ : Space E n₂ s₂} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

@[simp]
lemma symm_kAdelic (H : W.Splitting W₂ p) : H.symm.kAdelic = H.lAdelic := rfl

@[simp]
lemma symm_iAdelic (H : W.Splitting W₂ p) : H.symm.iAdelic = H.iAdelic := rfl

@[simp]
lemma symm_lCoord (H : W.Splitting W₂ p) : H.symm.lCoord = H.kCoord := rfl

@[simp]
lemma symm_iCoord (H : W.Splitting W₂ p) : H.symm.iCoord = H.iCoord := rfl

@[simp]
lemma symm_symm (H : W.Splitting W₂ p) : H.symm.symm = H := rfl

/-- For the composite of the splittings A of W and B of the complement W₀, the coordinate
`lCoord` (which reads off the coefficients of the dual frame l) has the block rows of A and of B,
the latter after the projection `A.iCoord` to W₀. -/
@[simp]
lemma comp_lCoord : (A.comp B).lCoord = fromRows A.lCoord (B.lCoord * A.iCoord) := by
  simp [lCoord, iCoord, comp_kAdelic, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.mul_assoc]

end CompositeSplitting

/-!
## Shifts of an isotropic line and partial means

The splitting `A` splits off a hyperbolic plane with isotropic vectors u (its frame) and u' (the
frame of `A.symm`), and the frame k of `D` is the image in W of the frame of `B`. The shifts
n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` move u and u' along k. Each statement
about `A` has a second form for `A.symm`, with the two signs exchanged.
-/

section PartialMeans

open Matrix Exchange WeilData IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

/-- For an adele e, the group of the points g that fix e·k, where k is the frame of D. If e is an
idempotent, these are the points that fix the frame at the places where e is 1. -/
def frameStabilizer (D : W.Splitting W₁ p) (e : 𝔸 E) : Subgroup (G E s) where
  carrier := {g : G E s | g.adeleMatrix * e • D.kAdelic = e • D.kAdelic}
  mul_mem' {g h : G E s} hg hh := by
    change (g * h).adeleMatrix * e • D.kAdelic = e • D.kAdelic
    rw [G.adeleMatrix_mul, Matrix.mul_assoc, hh, hg]
  one_mem' := by simp
  inv_mem' {g : G E s} hg := by
    change g⁻¹.adeleMatrix * e • D.kAdelic = e • D.kAdelic
    rw [← hg, ← Matrix.mul_assoc, ← G.adeleMatrix_mul, inv_mul_cancel, hg]
    simp

lemma mem_frameStabilizer {D : W.Splitting W₁ p} {e : 𝔸 E} {g : G E s} :
    g ∈ D.frameStabilizer e ↔ g.adeleMatrix * e • D.kAdelic = e • D.kAdelic :=
  Iff.rfl

lemma ActsOnFrame.mul {D : W.Splitting W₁ p} {g h : G E s} {a b : Matrix p p (𝔸 E)}
    (hg : D.ActsOnFrame g a) (hh : D.ActsOnFrame h b) : D.ActsOnFrame (g * h) (a * b) := by
  rw [ActsOnFrame, G.adeleMatrix_mul, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg,
    Matrix.mul_assoc]

lemma ActsOnFrame.mem_frameStabilizer {D : W.Splitting W₁ p} {g : G E s}
    (hg : D.ActsOnFrame g 1) (e : 𝔸 E) : g ∈ D.frameStabilizer e := by
  rw [Splitting.mem_frameStabilizer, Matrix.mul_smul, hg, Matrix.mul_one]

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

/-- The shift n₊(a) : u ↦ u − k aᴴ of the isotropic vector u of A by the image k in W of the frame
of B. Here a is an adelic row. It is a central element of the radical for the splitting
`A.symm.comp B`. -/
noncomputable def lineShift (a : Matrix Unit p (𝔸 E)) : G E s :=
  (A.symm.comp B).radicalCentre (fromBlocks 0 a 0 0)

lemma lineShift_add (a b : Matrix Unit p (𝔸 E)) :
    A.lineShift B (a + b) = A.lineShift B a * A.lineShift B b := by
  simp [lineShift, ← AddChar.map_add_eq_mul, fromBlocks_add]

lemma lineShift_zero : A.lineShift B 0 = 1 := by simp [lineShift]

@[fun_prop]
lemma continuous_lineShift : Continuous (A.lineShift B) := by
  unfold lineShift
  fun_prop

lemma lineShift_mem {a : Matrix Unit p (𝔸 E)} (ha : a ∈ ratMatrices E Unit p) :
    A.lineShift B a ∈ W.Γ := by
  obtain ⟨a₀, rfl⟩ := ha
  simp [lineShift, mem_ratMatrices, ratAdeles]

/-- The shift n₊(a) carries the frame (u, k) of the composite of A and B, k the image in W of the
frame of B, to (u − k aᴴ, k). -/
lemma actsOnFrame_lineShift (a : Matrix Unit p (𝔸 E)) :
    (A.comp B).ActsOnFrame (A.lineShift B a) (fromBlocks 1 0 (-aᴴ) 1) := by
  -- compare the two sides on the column of `u` and on those of the frame of B
  ext i (j | j) <;> simp [lineShift, comp_kAdelic, fromBlocks_conjTranspose, sub_eq_add_neg,
    Matrix.mul_add, fromCols_mul_fromBlocks, Matrix.mul_assoc, Matrix.add_mul,
    fromCols_mul_fromRows]

variable (D : W.Splitting W₁ p) (T : Matrix p p E) (f : G E s → ℂ)

/-- The partial mean f⁺(g): the mean, over the adelic rows b modulo the rational rows, of the
coefficient of f along D at T at the point n₋(b) g, where n₋(b) = `A.symm.lineShift B b`. The
partial mean for `A.symm` is f⁻. -/
noncomputable def partialMean (g : G E s) : ℂ :=
  quotMean (ratMatrices E Unit p) fun b : Matrix Unit p (𝔸 E) ↦
    D.centreCoeff T f (A.symm.lineShift B b * g)

/-- The function φ⁺_g(a) = f⁺(n₊(a) g) of an adelic row a, where f⁺ is the partial mean and
n₊(a) = `A.lineShift B a`. The function for `A.symm` is φ⁻_g. -/
noncomputable def shiftedMean (g : G E s) (a : Matrix Unit p (𝔸 E)) : ℂ :=
  A.partialMean B D T f (A.lineShift B a * g)

lemma shiftedMean_apply_zero (g : G E s) :
    A.shiftedMean B D T f g 0 = A.partialMean B D T f g := by
  rw [shiftedMean, lineShift_zero, one_mul]

variable {A B D T f}

/-- If the partial mean f⁺ is not zero at g, then the coefficient of f along D at T is not zero at
some point n₋(b) g. -/
lemma exists_centreCoeff_ne_zero {g : G E s} (h_ne : A.partialMean B D T f g ≠ 0) :
    ∃ b : Matrix Unit p (𝔸 E), D.centreCoeff T f (A.symm.lineShift B b * g) ≠ 0 := by
  by_contra! h_zero
  simp [partialMean, h_zero] at h_ne

omit [WeilData E] in
/-- If the frame of D is the image of the frame of B, the coordinate `D.lCoord` is that of B after
the projection to the complement W₀. -/
lemma lCoord_eq_lCoord_mul_iCoord (hD : D.kAdelic = A.iAdelic * B.kAdelic) :
    D.lCoord = B.lCoord * A.iCoord := by
  simp [lCoord, iCoord, hD, Matrix.mul_assoc]

/-- If the frame of D is the image of the frame of B, the shifts n₊(a) fix it. -/
lemma actsOnFrame_lineShift_one (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (a : Matrix Unit p (𝔸 E)) : D.ActsOnFrame (A.lineShift B a) 1 := by
  simp [lineShift, hD, Matrix.mul_assoc, Matrix.add_mul]

/-- Let the frame of `D` be the image under `A` of the frame of `B` (`hD`), and for adelic rows a, b
let n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` be the shifts of the two isotropic
vectors of `A` by the frame of `D`: n₊(a) is u ↦ u − k aᴴ on the vector u, and n₋(b) does the same
for the other vector. Then n₊(a) n₋(b) = z(−aᴴ b) n₋(b) n₊(a), where z = `D.radicalCentre`
parametrises the centre of the unipotent radical of the stabiliser of the frame of `D`. -/
lemma lineShift_mul_lineShift_symm (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (a b : Matrix Unit p (𝔸 E)) :
    A.lineShift B a * A.symm.lineShift B b =
      D.radicalCentre (-(aᴴ * b)) * (A.symm.lineShift B b * A.lineShift B a) := by
  refine G.ext_adeleMatrix ?_
  -- Both shifts are 1 plus terms of square zero; the cross terms differ by k (bᴴ a − aᴴ b) k*ε.
  simp [lineShift, G.adeleMatrix_mul, hD, lCoord_eq_lCoord_mul_iCoord hD, sub_eq_add_neg,
    Matrix.mul_add, Matrix.add_mul, comp_kAdelic, fromBlocks_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, Matrix.mul_assoc]
  abel

/-- Let the frame of D be the image of the frame of B and let f be automorphic. The coefficient
along D at T at the point n₋(b) n₊(a) g is ψ(−tr T aᴴ b) times that at n₊(a) n₋(b) g. -/
lemma centreCoeff_lineShift_symm_mul_lineShift (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (a b : Matrix Unit p (𝔸 E)) (g : G E s) :
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) =
      stdAddChar E (T.map toAdele * -(aᴴ * b)).trace *
        D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g)) := by
  rw [← mul_assoc (A.lineShift B a), lineShift_mul_lineShift_symm hD, mul_assoc, mul_assoc,
    D.centreCoeff_radicalCentre_mul hf]

/-- If the frame of D is the image of the frame of B and f is automorphic, then the coefficient of f
along D at T at the point n₊(a) g is a continuous function of a, periodic under rational rows. -/
lemma isContPeriodic_centreCoeff_lineShift (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (g : G E s) :
    IsContPeriodic (ratMatrices E Unit p)
      fun a : Matrix Unit p (𝔸 E) ↦ D.centreCoeff T f (A.lineShift B a * g) := by
  refine ⟨by fun_prop (disch := exact hf), fun γ hγ a ↦ ?_⟩
  simp only [lineShift_add, mul_assoc]
  exact D.centreCoeff_rat_mul_of_actsOnFrame_one hf (A.lineShift_mem B hγ)
    (actsOnFrame_lineShift_one hD γ) _

/-- If the frame of D is the image of the frame of B and f is automorphic, the partial mean f⁺ is
continuous. -/
lemma continuous_partialMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f) :
    Continuous (A.partialMean B D T f) := by
  -- The mean is an integral over a compact quotient of a jointly continuous function.
  unfold partialMean quotMean
  refine (continuous_parametric_integral_of_continuous
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_lift_prod_right ?_) isCompact_univ).congr
      fun _ ↦ MeasureTheory.setIntegral_univ
  simp only [Function.uncurry_apply_pair,
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _).apply_out_mk]
  exact (D.continuous_centreCoeff hf).comp (by fun_prop)

/-- If the frame of D is the image of the frame of B, the partial mean is additive on automorphic
functions. -/
lemma partialMean_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    {f' : G E s → ℂ} (hf' : IsAutFunction W f') (g : G E s) :
    A.partialMean B D T (f + f') g = A.partialMean B D T f g + A.partialMean B D T f' g := by
  simp only [partialMean, D.centreCoeff_add hf hf']
  exact MeasureTheory.integral_add
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf g).integrable_out
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf' g).integrable_out

/-- If the frame of D is the image of the frame of B and f is automorphic, the partial mean f⁺ is
left invariant under all shifts n₋(b). -/
lemma partialMean_lineShift_symm_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.partialMean B D T f (A.symm.lineShift B b * g) = A.partialMean B D T f g := by
  simpa only [partialMean, lineShift_add, mul_assoc] using
    quotMean_translate (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf g) b

/-- Let the frame of D be the image of the frame of B and let f be automorphic. Left translation by
the element z(M) of the centre of the radical for D divides the partial mean f⁺ by ψ(tr TM). -/
lemma partialMean_radicalCentre_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (M : Matrix p p (𝔸 E)) (g : G E s) :
    stdAddChar E (T.map toAdele * M).trace * A.partialMean B D T f (D.radicalCentre M * g) =
      A.partialMean B D T f g := by
  have h_comm (b : Matrix Unit p (𝔸 E)) :
      A.symm.lineShift B b * D.radicalCentre M = D.radicalCentre M * A.symm.lineShift B b := by
    simpa using D.mul_radicalCentre (actsOnFrame_lineShift_one (A := A.symm) hD b) M
  simp only [partialMean, ← quotMean_const_mul, ← mul_assoc (A.symm.lineShift B _), h_comm]
  simp only [mul_assoc, D.centreCoeff_radicalCentre_mul hf]

/-- Replacing g by n₊(a) g translates φ⁺_g by a. -/
lemma shiftedMean_lineShift_mul (a x : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f (A.lineShift B a * g) x = A.shiftedMean B D T f g (x + a) := by
  rw [shiftedMean, shiftedMean, lineShift_add, mul_assoc]

/-- Replacing g by n₊(a) g multiplies φ⁻_g(b) by ψ(−tr T aᴴ b), for f automorphic and the frame of D
the image of the frame of B. -/
lemma shiftedMean_symm_lineShift_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (a b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.symm.shiftedMean B D T f (A.lineShift B a * g) b =
      stdAddChar E (T.map toAdele * -(aᴴ * b)).trace * A.symm.shiftedMean B D T f g b := by
  -- Move n₊(a) to the left, where it fixes f⁻.
  have h_fix : A.symm.partialMean B D T f (A.lineShift B a * (A.symm.lineShift B b * g)) =
      A.symm.partialMean B D T f (A.symm.lineShift B b * g) :=
    partialMean_lineShift_symm_mul (A := A.symm) hD hf a _
  rw [shiftedMean, shiftedMean, ← h_fix, ← mul_assoc (A.lineShift B a),
    lineShift_mul_lineShift_symm hD, mul_assoc, mul_assoc,
    partialMean_radicalCentre_mul (A := A.symm) hD hf]

/-- Let the frame of D be the image of the frame of B and let f be automorphic. For a rational row
a₀, the value φ⁺_g(a₀ + a) is the Fourier coefficient at −T a₀ᴴ of the function that sends b to the
coefficient of f along D at T at the point n₋(b) n₊(a) g. -/
lemma shiftedMean_rat_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (a₀ : Matrix Unit p E) (a : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f g (a₀.map toAdele + a) =
      quotMean (ratMatrices E Unit p) fun b : Matrix Unit p (𝔸 E) ↦
        stdAddChar E ((-(T * a₀ᴴ)).map toAdele * b).trace *
          D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by
  -- Move n₊(a₀) to the left, where it fixes the coefficient along D.
  have h_rat (x : G E s) :
      D.centreCoeff T f (A.lineShift B (a₀.map toAdele) * x) = D.centreCoeff T f x :=
    D.centreCoeff_rat_mul_of_actsOnFrame_one hf (A.lineShift_mem B ⟨a₀, rfl⟩)
      (actsOnFrame_lineShift_one hD _) x
  have h_index (b : Matrix Unit p (𝔸 E)) :
      T.map toAdele * -((a₀.map toAdele)ᴴ * b) = (-(T * a₀ᴴ)).map toAdele * b := by
    simp [Matrix.map_neg, Matrix.map_mul, Matrix.mul_assoc]
  simp only [shiftedMean, partialMean, lineShift_add, mul_assoc,
    centreCoeff_lineShift_symm_mul_lineShift hD hf (a₀.map toAdele), h_rat, h_index]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If
φ⁺_{g'} = c φ⁺_g, then the coefficient of f along D at T at each point n₋(b) n₊(a) g' is c times
that at n₋(b) n₊(a) g. -/
lemma centreCoeff_eq_mul_of_shiftedMean_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) (a b : Matrix Unit p (𝔸 E)) :
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g')) =
      c * D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by
  -- As T is invertible, the values φ⁺(a₀ + a) are all the Fourier coefficients in b.
  let F (x : G E s) (b : Matrix Unit p (𝔸 E)) : ℂ :=
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * x))
  have hF (x : G E s) : IsContPeriodic (ratMatrices E Unit p) (F x) :=
    isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _
  have h_sub : IsContPeriodic (ratMatrices E Unit p) fun b ↦ F g' b - c * F g b :=
    ⟨(hF g').1.sub ((hF g).1.const_mul c), fun γ hγ b ↦ by simp [(hF g').2 γ hγ, (hF g).2 γ hγ]⟩
  refine sub_eq_zero.1 (eq_zero_of_quotMean_mul_eq_zero h_sub (fun (R : Matrix p Unit E) _ ↦ ?_) b)
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : Matrix Unit p E, -(T * a₀ᴴ) = R := ⟨-(T⁻¹ * R)ᴴ, by simp [hT]⟩
  let χ (b : Matrix Unit p (𝔸 E)) : ℂ := stdAddChar E ((-(T * a₀ᴴ)).map toAdele * b).trace
  calc quotMean (ratMatrices E Unit p) (fun b ↦ χ b * (F g' b - c * F g b))
    _ = quotMean (ratMatrices E Unit p) (fun b ↦ χ b * F g' b) -
          c * quotMean (ratMatrices E Unit p) fun b ↦ χ b * F g b := by
      simp only [mul_sub, mul_left_comm _ c, ← quotMean_const_mul]
      exact MeasureTheory.integral_sub (isContPeriodic_mul (hF g') _).integrable_out
        ((isContPeriodic_mul (hF g) _).integrable_out.const_mul c)
    _ = A.shiftedMean B D T f g' (a₀.map toAdele + a) -
          c * A.shiftedMean B D T f g (a₀.map toAdele + a) := by
      rw [shiftedMean_rat_add hD hf, shiftedMean_rat_add hD hf]
    _ = 0 := by simp [h_eq]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If
φ⁺_{g'} = c φ⁺_g, then φ⁻_{g'} = c φ⁻_g. -/
lemma shiftedMean_symm_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) :
    A.symm.shiftedMean B D T f g' = c • A.symm.shiftedMean B D T f g := by
  -- The order of the two shifts matters only by a character that does not depend on the point.
  funext b
  have h_point (a : Matrix Unit p (𝔸 E)) :
      D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g')) =
        c * D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g)) := by
    have h_swap (x : G E s) : D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * x)) =
        stdAddChar E (T.map toAdele * -(bᴴ * a)).trace *
          D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * x)) :=
      centreCoeff_lineShift_symm_mul_lineShift (A := A.symm) hD hf b a x
    rw [h_swap, h_swap, centreCoeff_eq_mul_of_shiftedMean_eq_smul hD hf hT h_eq, mul_left_comm]
  simp [shiftedMean, partialMean, h_point]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If φ⁺_g is zero,
then the coefficient of f along D at T is zero at g. -/
lemma centreCoeff_eq_zero_of_shiftedMean_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g : G E s}
    (h_zero : A.shiftedMean B D T f g = 0) : D.centreCoeff T f g = 0 := by
  simpa [lineShift_zero] using
    centreCoeff_eq_mul_of_shiftedMean_eq_smul (c := 0) (g := g) hD hf hT (by simp [h_zero]) 0 0

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If φ⁺_g is zero,
then so is φ⁻_g. -/
lemma shiftedMean_symm_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (hT : T.det ≠ 0) {g : G E s} (h_zero : A.shiftedMean B D T f g = 0) :
    A.symm.shiftedMean B D T f g = 0 := by
  simpa using shiftedMean_symm_eq_smul (c := 0) (g := g) hD hf hT (by simp [h_zero])

end PartialMeans

/-!
## Singularity of the partial mean

Invariance under the shears at a nonempty set of places spreads, by strong approximation for the
additive group, first to the centre of the radical for `A` and then to the whole radical.
-/

section Singularity

open Matrix Exchange WeilData

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

/-- For an adele e and a point g, the condition that the partial mean f⁺ takes the same value at g
and ν g for every shear ν, that is, every ν with matrix 1 + ē·uc − e·a. Here u = `A.kAdelic` is the
isotropic vector of A, c is a row with cu = 0, and a is arbitrary. If e is the idempotent of a set
of places U disjoint from its conjugate, such a ν is 1 + uc on Ū and 1 outside U ∪ Ū. -/
def ShearInvariant (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p) (D : W.Splitting W₁ p)
    (T : Matrix p p E) (f : G E s → ℂ) (e : 𝔸 E) (g : G E s) : Prop :=
  ∀ ⦃ν : G E s⦄ (c : Matrix Unit n (𝔸 E)) (a : Matrix n n (𝔸 E)),
    c * A.kAdelic = 0 →
    ν.adeleMatrix = 1 + (star e • (A.kAdelic * c :) - e • a) →
    A.partialMean B D T f (ν * g) = A.partialMean B D T f g

/-- The Fourier coefficient of f along the composite of the splittings A (one line) and B, at the
block diagonal matrix 0 ⊕ T. -/
noncomputable abbrev borderedCentreCoeff (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    (T : Matrix p p E) (f : G E s → ℂ) : G E s → ℂ :=
  (A.comp B).centreCoeff (fromBlocks 0 0 0 T) f

variable {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {D : W.Splitting W₁ p}

/-- If the frame of D is the image of the frame of B, the central element for the composite of A and
B with blocks z, b, c, N is the product of the central element for D at N, the shift n₋(b − cᴴ) and
the central element for A at z. -/
lemma radicalCentre_comp_fromBlocks (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (z : Matrix Unit Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (c : Matrix p Unit (𝔸 E))
    (N : Matrix p p (𝔸 E)) :
    (A.comp B).radicalCentre (fromBlocks z b c N) =
      D.radicalCentre N * (A.symm.lineShift B (b - cᴴ) * A.radicalCentre z) := by
  refine G.ext_adeleMatrix ?_
  simp [lineShift, G.adeleMatrix_mul, hD, lCoord_eq_lCoord_mul_iCoord hD, sub_eq_add_neg,
    Matrix.mul_add, Matrix.add_mul, comp_kAdelic, fromBlocks_conjTranspose, fromBlocks_add,
    fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_assoc]
  abel

/-- Let `A` split one hyperbolic plane off `W` over `W₀`, `B` split `p` planes off `W₀` over `W₂`,
and `D` split `p` planes off `W` over `W₁`. Let the frame of `D` be the image under `A` of the frame
of `B` (`hD`), and let `f` be automorphic. Then the coefficient of `f` along the composite of `A`
and `B` at `0 ⊕ T` is the mean, over the centre of the radical for `A`, of the partial mean f⁺. Here
f⁺(g) is the mean over adelic rows `b` modulo rational rows of the coefficient of `f` along `D` at
`T` at `n₋(b) g`. -/
lemma borderedCentreCoeff_eq_quotMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) (T : Matrix p p E) (g : G E s) :
    A.borderedCentreCoeff B T f g =
      quotMean (ratMatrices E Unit Unit) fun z : Matrix Unit Unit (𝔸 E) ↦
        A.partialMean B D T f (A.radicalCentre z * g) := by
  -- The integrand `Φ M` depends only on M₁₁, on M₁₂ − M₂₁ᴴ and on M₂₂. Take the mean over M₂₂, then
  -- over M₁₂ and M₂₁, then over M₁₁.
  let Φ (M : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E)) : ℂ :=
    stdAddChar E ((fromBlocks 0 0 0 T).map toAdele * M).trace * f ((A.comp B).radicalCentre M * g)
  have hΦ : IsContPeriodic (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) Φ :=
    isDualFamily_ratMatrices.isContPeriodic_mul (isContPeriodic_radicalCentre _ hf g) _
  have hΦ_eq (z : Matrix Unit Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (c : Matrix p Unit (𝔸 E))
      (N : Matrix p p (𝔸 E)) :
      Φ (fromBlocks z b c N) = stdAddChar E (T.map toAdele * N).trace *
        f (D.radicalCentre N * (A.symm.lineShift B (b - cᴴ) * (A.radicalCentre z * g))) := by
    simp [Φ, radicalCentre_comp_fromBlocks hD, mul_assoc, fromBlocks_map, fromBlocks_multiply,
      trace]
  let φ₁ : Matrix Unit Unit (𝔸 E) × Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) →+
      Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) :=
    .mk' (fun (z, M) ↦ fromBlocks z M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)
      fun _ _ ↦ by rw [fromBlocks_add]; rfl
  let φ₂ : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) × Matrix p p (𝔸 E) →+
      Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) :=
    .mk' (fun (M, N) ↦ fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ N)
      fun _ _ ↦ by rw [fromBlocks_add]; rfl
  let π : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) →+ Matrix Unit p (𝔸 E) :=
    .mk' (fun M ↦ M.toBlocks₁₂ - M.toBlocks₂₁ᴴ)
      fun _ _ ↦ by ext1; simp [toBlocks₁₂, toBlocks₂₁, add_sub_add_comm]
  obtain ⟨hφ₁, hφ₂, hπ⟩ : Continuous φ₁ ∧ Continuous φ₂ ∧ Continuous π := by
    simp only [φ₁, φ₂, π, AddMonoidHom.mk'_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have hφ₁_rat : ∀ z ∈ ratMatrices E Unit Unit, ∀ M ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p),
      φ₁ (z, M) ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p) := by
    simp +contextual [φ₁, mem_ratMatrices, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  have hφ₂_rat : ∀ M ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p), ∀ N ∈ ratMatrices E p p,
      φ₂ (M, N) ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p) := by
    simp +contextual [φ₂, mem_ratMatrices, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁]
  have h_inner (z : Matrix Unit Unit (𝔸 E)) :
      (quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M))) =
        A.partialMean B D T f (A.radicalCentre z * g) := by
    have hΦz : IsContPeriodic (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M)) :=
      ⟨hΦ.1.comp (by fun_prop), fun γ hγ M ↦ by
        simpa [← map_add] using hΦ.2 _ (hφ₁_rat 0 (zero_mem _) γ hγ) (φ₁ (z, M))⟩
    calc (quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M)))
      _ = quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦
            quotMean (ratMatrices E p p) fun N ↦ Φ (φ₁ (z, φ₂ (M, N))) :=
        (quotMean_quotMean _ hΦz _ φ₂ hφ₂ hφ₂_rat
          fun M ↦ ⟨(M, M.toBlocks₂₂), M.fromBlocks_toBlocks⟩).symm
      _ = quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦
            D.centreCoeff T f (A.symm.lineShift B (π M) * (A.radicalCentre z * g)) := by
        simp [φ₁, φ₂, π, hΦ_eq, centreCoeff]
      _ = A.partialMean B D T f (A.radicalCentre z * g) := by
        refine quotMean_comp _ π (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _) ?_
          (fun b ↦ ⟨fromBlocks 0 b 0 0, by simp [π]⟩) hπ
        rintro _ ⟨M, rfl⟩
        exact ⟨M.toBlocks₁₂ - M.toBlocks₂₁ᴴ, by ext1; simp [π, toBlocks₁₂, toBlocks₂₁]⟩
  simp only [← h_inner]
  exact (quotMean_quotMean _ hΦ _ φ₁ hφ₁ hφ₁_rat
    fun M ↦ ⟨(M.toBlocks₁₁, M), M.fromBlocks_toBlocks⟩).symm

/-- If the frame of D is the image of the frame of B, the centre of the radical for A fixes it. -/
lemma actsOnFrame_radicalCentre_one (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (z : Matrix Unit Unit (𝔸 E)) : D.ActsOnFrame (A.radicalCentre z) 1 := by
  simp [hD, Matrix.add_mul, Matrix.mul_assoc]

/-- Let the frame of `D` be the image under `A` of the frame of `B` (`hD`), let `f` be automorphic,
`T` a p×p matrix over E and `U` a nonempty set of finite places, and let f⁺(x) be the mean, over
adelic rows b modulo rational rows, of the Fourier coefficient of `f` along `D` at `T` at
`A.symm.lineShift B b * x`. If f⁺ takes the same value at `g` and at νg for every shear
ν = 1 + ē·uc − e·a (e the idempotent adele of `U`, u = `A.kAdelic`, cu = 0), then
f⁺(`A.radicalCentre z * g`) = f⁺(g) for every adelic 1×1 matrix `z`. -/
lemma ShearInvariant.partialMean_radicalCentre_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    ∀ z : Matrix Unit Unit (𝔸 E),
      A.partialMean B D T f (A.radicalCentre z * g) = A.partialMean B D T f g := by
  -- The function of z is continuous and invariant under rational z and under z supported on U; the
  -- sums of these are dense.
  let e : 𝔸 E := idemAdele U
  suffices h_dense : ∀ (Y : Matrix Unit Unit E) (y : Matrix Unit Unit (𝔸 E)),
      A.partialMean B D T f (A.radicalCentre (Y.map toAdele + e • y) * g) =
        A.partialMean B D T f g from
    (denseRange_rat_matrix_add hU 1).eq (fun ⟨Y, y⟩ ↦ by simpa using h_dense Y y)
      ((continuous_partialMean hD hf).comp (by fun_prop))
  intro Y y
  -- A rational point of the centre commutes with the shifts n₋(b) and fixes the frame of D.
  have h_rat (x : G E s) :
      A.partialMean B D T f (A.radicalCentre (Y.map toAdele) * x) = A.partialMean B D T f x := by
    have h_comm (b : Matrix Unit p (𝔸 E)) :
        A.symm.lineShift B b * A.radicalCentre (Y.map toAdele) =
          A.radicalCentre (Y.map toAdele) * A.symm.lineShift B b := by
      have h_frame : A.ActsOnFrame (A.symm.lineShift B b) 1 := by
        simp [lineShift, comp_kAdelic, Matrix.add_mul, Matrix.mul_assoc]
      simpa using A.mul_radicalCentre h_frame (Y.map toAdele)
    simp only [partialMean, ← mul_assoc (A.symm.lineShift B _), h_comm]
    have h_mem : A.radicalCentre (Y.map toAdele) ∈ W.Γ := A.radicalCentre_mem ⟨Y, rfl⟩
    simp only [mul_assoc, D.centreCoeff_rat_mul_of_actsOnFrame_one hf h_mem
      (actsOnFrame_radicalCentre_one hD _)]
  -- A point of the centre supported on U ∪ Ū is a shear.
  have h_mat : (A.radicalCentre (e • y)).adeleMatrix =
      1 + (star e • (A.kAdelic * -(yᴴ * A.lCoord) :) - e • -(A.kAdelic * y * A.lCoord)) := by
    rw [adeleMatrix_radicalCentre]
    simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
  rw [AddChar.map_add_eq_mul, mul_assoc, h_rat, h_shear _ _ (by simp [Matrix.mul_assoc]) h_mat]

/-- Let the frame of D be the image of the frame of B, let f be automorphic and U a nonempty set of
finite places. If the partial mean f⁺ is invariant at g under the shears for U, then f⁺(g) is the
coefficient of f along the composite of A and B at 0 ⊕ T. -/
lemma ShearInvariant.borderedCentreCoeff_eq (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    A.borderedCentreCoeff B T f g = A.partialMean B D T f g := by
  simp [borderedCentreCoeff_eq_quotMean hD hf, h_shear.partialMean_radicalCentre_mul hD hf hU]

/-- Let the frame of D be the image of the frame of B, let f be automorphic, T a p×p matrix over E
and U a nonempty set of finite places. Let f⁺(g) be the mean over adelic rows b, modulo rational
ones, of the coefficient of f along D at T at n₋(b) g. Suppose f⁺ is invariant at all points z g,
for z in the adelic centre of the radical for A, under the shears for U: the ν with matrix
1 + ē·uc − e·a, where e is the idempotent of U, u the isotropic vector of A and cu = 0. Then the
coefficient of f along the composite of A and B at 0 ⊕ T is invariant at g under the elements
`A.radicalElement c z` of the adelic radical for A. -/
lemma borderedCentreCoeff_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
  {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty)
    {g : G E s} (h_shear : ∀ z : Matrix Unit Unit (𝔸 E),
      A.ShearInvariant B D T f (idemAdele U) (A.radicalCentre z * g))
    (z : Matrix Unit Unit (𝔸 E)) :
    ∀ c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E),
      A.borderedCentreCoeff B T f (A.radicalElement c z * g) = A.borderedCentreCoeff B T f g := by
  let e : 𝔸 E := idemAdele U
  -- By strong approximation it suffices to take `c = W₀.x⁻¹ Y + e • y` with `Y` rational.
  refine (denseRange_rat_matrix_add hU W₀.x).eq fun ⟨Y, y⟩ ↦ ?_
  -- The rational point `A.radicalElement (W₀.x⁻¹ Y) 0` acts on the frame of `A.comp B` by a
  -- unipotent matrix `u` with `uᴴ (0 ⊕ T) u = 0 ⊕ T`.
  let Y₀ : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E) := W₀.x⁻¹.val * Y.map toAdele
  let u : Matrix (Unit ⊕ p) (Unit ⊕ p) E := fromBlocks 1 (Yᴴ * W₀.J * B.k) 0 1
  have h_frame : (A.comp B).ActsOnFrame (A.radicalElement Y₀ 0) (u.map toAdele) := by
    have hB : B.kAdelic = W₀.x⁻¹.val * B.k.map toAdele := rfl
    simp [Y₀, u, hB, ← Matrix.mul_assoc, add_comm, map_J, comp_kAdelic, actsOnFrame_radicalElement,
      radicalElement_mul_iAdelic, Matrix.add_mul, fromBlocks_map, fromCols_mul_fromBlocks]
  have h_rat (g' : G E s) :
      A.borderedCentreCoeff B T f (A.radicalElement Y₀ 0 * g') =
        A.borderedCentreCoeff B T f g' := by
    rw [borderedCentreCoeff,
      centreCoeff_rat_mul _ hf _ (A.radicalElement_mem_Gamma Y (by simp)) u h_frame]
    simp [u, fromBlocks_conjTranspose, fromBlocks_multiply]
  -- The centre of the radical for `A` pairs trivially with `0 ⊕ T`.
  have h_centre (M : Matrix Unit Unit (𝔸 E)) (g' : G E s) :
      A.borderedCentreCoeff B T f (A.radicalCentre M * g') = A.borderedCentreCoeff B T f g' := by
    simpa [radicalCentre_comp_fromBlocks hD, lineShift_zero, fromBlocks_map, fromBlocks_multiply]
      using centreCoeff_radicalCentre_mul (A.comp B) hf (T := fromBlocks 0 0 0 T)
        (fromBlocks M 0 0 0) g'
  -- The element `ν` of the radical is a shear, and it commutes with the centre.
  let ν : G E s := A.radicalElement (e • y) 0
  have h_local : A.borderedCentreCoeff B T f (ν * g) = A.borderedCentreCoeff B T f g := by
    let c₁ : Matrix Unit n (𝔸 E) := yᴴ * stdForm E (hyperbolicSigns p ⊕ᵥ s₂) *
      (A.iCoord - toAdele (2⁻¹ : E) • e • y * A.lCoord)
    have h_mat : ν.adeleMatrix = 1 + (star e • (A.kAdelic * c₁ :) - e •
      (A.iAdelic * y * A.lCoord)) := by
      simp [ν, c₁, Splitting.radicalElement, Matrix.mul_assoc, sub_eq_add_neg, Matrix.mul_add]
      module
    have h_comm (w : Matrix Unit Unit (𝔸 E)) :
        A.radicalCentre w * (ν * g) = ν * (A.radicalCentre w * g) := by
      rw [← mul_assoc ν, A.mul_radicalCentre (A.actsOnFrame_radicalElement _ _), mul_assoc]
      simp [ν]
    simp only [borderedCentreCoeff_eq_quotMean hD hf, h_comm,
      h_shear _ c₁ _ (by simp [c₁, sub_eq_add_neg, Matrix.mul_assoc, Matrix.add_mul]) h_mat]
  -- The element is a product of a rational point, a point of the centre and the shear.
  let z' : Matrix Unit Unit (𝔸 E) :=
    z - toAdele (j : E) • Y₀ᴴ * stdForm E (hyperbolicSigns p ⊕ᵥ s₂) * (e • y)
  have h_central : A.radicalCentre (-toAdele (j * 2 : E)⁻¹ • z') = A.radicalElement 0 z' := by
    change A.radicalElement 0 (-toAdele (j * 2 : E) • -toAdele (j * 2 : E)⁻¹ • z') = _
    rw [smul_smul, neg_mul_neg, ← map_mul, mul_inv_cancel₀ (by simp [j_ne_zero]), map_one, one_smul]
  have h_split : A.radicalElement (Y₀ + e • y) z =
      A.radicalElement Y₀ 0 * (A.radicalElement 0 z' * ν) := by
    simp [ν, z', radicalElement_mul]
  rw [h_split, mul_assoc, mul_assoc, h_rat, ← h_central, h_centre, h_local]

/-- Singularity. Let the frame of D be the image of the frame of B, let f be automorphic, T a p×p
matrix over E, U a nonempty set of finite places and e an adele. Let f⁺(g) be the mean over adelic
rows b, modulo rational ones, of the coefficient of f along D at T at n₋(b) g. Suppose f⁺ is
invariant under the shears 1 + 1̄_U·uc − 1_U·a for U (1_U the idempotent of U, u the isotropic
vector of A, cu = 0) at all points that fix e·k, k the frame of D. If g and h g fix e·k, for
h = `A.radicalElement c z` in the adelic radical of the stabiliser of the line of A, then
f⁺(h g) = f⁺(g). -/
lemma partialMean_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty) {e : 𝔸 E}
    (h_shear : ∀ g ∈ D.frameStabilizer e, A.ShearInvariant B D T f (idemAdele U) g) {g : G E s}
    {c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E)} {z : Matrix Unit Unit (𝔸 E)}
    (hg : g ∈ D.frameStabilizer e) (h_mem : A.radicalElement c z * g ∈ D.frameStabilizer e) :
    A.partialMean B D T f (A.radicalElement c z * g) = A.partialMean B D T f g := by
  calc A.partialMean B D T f (A.radicalElement c z * g)
    _ = A.borderedCentreCoeff B T f (A.radicalElement c z * g) :=
      ((h_shear _ h_mem).borderedCentreCoeff_eq hD hf hU).symm
    _ = A.borderedCentreCoeff B T f g := borderedCentreCoeff_radicalElement_mul hD hf hU
      (fun w ↦ h_shear _ (mul_mem ((actsOnFrame_radicalCentre_one hD w).mem_frameStabilizer e) hg))
      z c
    _ = A.partialMean B D T f g := (h_shear g hg).borderedCentreCoeff_eq hD hf hU

end Singularity

end New.Space.Splitting

end GrhPort5

-- Lib.Weil.DualPair.ThetaIntegrals
section GrhPort6

/-!
# Terms of theta kernels at rational matrices and basic laws of theta integrals

This file studies the theta kernel `New.pairTheta S T α β f` of a pair of hermitian spaces (S, T)
and the theta integral `New.Exchange.thetaIntegral S T α β f`, which is its integral over `[U(T)]`.
When S is split along an isotropic subspace (`New.Space.Splitting`), the terms of the kernel at
rational matrices are invariant under (x, h) ↦ (γ x, γ h) for rational γ in U(T). Some results
concern data with real part a Fock vector `v`, finite part `y ↦ φ (π y)` at the places `A` (where
`π` reads the components at `A`), and the vacuum elsewhere. For such data the file describes how the
two unitary groups act.

## Main definitions and results

* `New.Space.Splitting.exists_tsum_thetaTerm_le`: the terms are absolutely summable, with moderate
  growth in h.
* `New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le`: under a support condition on Ψ the
  sum of their absolute values is bounded in h.
* `New.Space.Splitting.hasIntegrableTerms_integrated_schrodingerOp`: so this sum is integrable over
  the adelic quotient of U(T) (`New.Space.Splitting.HasIntegrableTerms`).
* `New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_stdLevel`, `New.Exchange.thetaIntegral_pairWeil`:
  how the two unitary groups act.
* `New.Exchange.IsTargetBounded`: a growth bound on the kernel, under which the integral is linear
  in the datum (`New.Exchange.exists_linear_thetaIntegral`) and automorphic
  (`New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`).
* `New.Exchange.ReadsAt.isTargetBounded`: the bound holds when `F ≠ 0`, `v` has all moments finite
  and `φ` is locally constant of compact support and vanishes off the right invertible matrices.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)).
* `New.Space.integrated`, `New.Space.schrodingerOp`: The operators f ↦ v ⊗ f for a Fock vector v and
  f ↦ Ψ ⊗ f for a function Ψ on finite adelic vectors.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

/-!
## Terms of the theta kernel at rational matrices

Let S be split along an isotropic subspace (`New.Space.Splitting`, with frames k, l and complement
i). For a rational matrix x, `New.Space.Splitting.thetaTerm` is the term θ((ω(g, h) f)[x]) of the
theta kernel of the pair (S, T), where the slice f ↦ f[x] is `New.Space.Splitting.homSlice`.
-/

namespace New.Space.Splitting

open Complex Matrix ENNReal ContinuousLinearMap

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₀ p : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₀ : n₀ → ℤˣ}
  {S : Space E n s} {S₀ : Space E n₀ s₀} (D : S.Splitting S₀ p) (T : Space E n' s')
  (a b : AutChar E) (f : 𝒮 (S.hom T)) (g : G E s) (γ : U T.J) (x : Matrix n' p E) (h : G E s')

/-- For split S and a rational matrix x, the term θ((ω_{a,b}(g,h)f)[x]) of the theta kernel. Here
f[x] is the slice (`homSlice`) of f over the maps that send the isotropic frame `D.k` to x. -/
noncomputable def thetaTerm : ℂ :=
  θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) (pairWeil S T a b (g, h) f))

/-- The function h ↦ ∑ₓ |thetaTerm(g, x, h) · y(h)|, summed over rational matrices x, has finite
integral for the measure `T.quotMeasure` of the adelic quotient of U(T). The weight y is an optional
argument; without it y = 1. -/
abbrev HasIntegrableTerms (y : G E s' → ℂ := fun _ : G E s' ↦ 1) : Prop :=
  ∫⁻ h : G E s', ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x h * y h‖ₑ ∂T.quotMeasure < ⊤

/-- For a rational point γ of U(T), the term `New.Space.Splitting.thetaTerm` is unchanged when (x,
h) is replaced by (γ x, γ h). -/
lemma thetaTerm_ratEmbed_mul :
    D.thetaTerm T a b f g ((γ : Matrix n' n' E) * x) (T.ratEmbed γ * h) =
      D.thetaTerm T a b f g x h := by
  -- θ F is the value of F at 0, and the rational point (1, γ) acts by a linear substitution
  have h_rat (c : AutChar E) (F : 𝒮 (S₀.hom T)) :
      θ (S₀.hom T) (pairWeil S₀ T c b (1, T.ratEmbed γ) F) = θ (S₀.hom T) F := by
    rw [theta_apply, theta_apply, pairWeil_of_mem_Gamma S₀ T c b (one_mem _) ⟨γ, rfl⟩, mulVec_zero]
  unfold thetaTerm
  -- ω(g, γh) = ω(1, γ) ω(g, h), and 1 is a Levi element: `homSlice_levi` moves γ⁻¹ onto γx
  rw [← one_mul g, ← Prod.mk_mul_mk, ← rep_apply_apply, ← div_mul_cancel a, ← D.levi.map_one,
    homSlice_levi, ← map_inv, adeleMatrix_ratEmbed, ← ratMap, ratMap_mul_toAdele, map_smul]
  -- the Levi element 1 has determinant 1, so the scalar of `homSlice_levi` is 1
  simp [h_rat]

open scoped Matrix.Norms.L2Operator in
/-- For fixed g there are C and B such that every point h of U(T) has a rational translate γ h with
‖ω(g, γ h)‖ ≤ C ht(h)^B. -/
lemma _root_.New.exists_mem_norm_pairWeil_le_mul_height_pow (S : Space E n s) (T : Space E n' s')
    (a b : AutChar E) (g : G E s) :
    ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ h : G E s', ∃ γ ∈ T.Γ,
      ‖pairWeil S T a b (g, γ * h)‖ ≤ C * T.height h ^ B := by
  -- Write γ h = z y with z in a compact set and y real of norm at most ht(h) at each infinite
  -- place, and bound ω((g, z)(1, y)) by a power of the norm of y.
  obtain ⟨Ω, hΩ, h_reduce⟩ := T.exists_reduction_norm_le_height
  obtain ⟨C, hC⟩ :=
    exists_norm_pairWeil_mul_real_le S T a b ((isCompact_singleton (x := g)).prod hΩ)
  let N : ℕ := Fintype.card n * Fintype.card n'
  let c : ℝ := ∏ τ : NumberField.InfinitePlace E, ‖(((1 : GInf E s) τ : GL n ℂ) : Matrix n n ℂ)‖
  refine ⟨|C| * c ^ N, Fintype.card (NumberField.InfinitePlace E) * N, by positivity, fun h ↦ ?_⟩
  obtain ⟨γ, hγ, l, hz, hy, -⟩ := h_reduce h
  have h_eq : ((g, γ * h) : G E s × G E s') =
      (g, γ * h * (l.prod, 1)⁻¹) * (((1 : GInf E s), 1), (l.prod, 1)) :=
    Prod.ext (mul_one g).symm (inv_mul_cancel_right _ _).symm
  have h_norm : ∏ τ : NumberField.InfinitePlace E, ‖((l.prod τ : GL n' ℂ) : Matrix n' n' ℂ)‖ ≤
      T.height h ^ Fintype.card (NumberField.InfinitePlace E) := by
    simpa using Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun τ (_ : τ ∈ Finset.univ) ↦ hy τ
  refine ⟨γ, hγ, ?_⟩
  grw [h_eq, hC _ (Set.mk_mem_prod rfl hz) 1 l.prod, le_abs_self C, h_norm, mul_pow,
    ← pow_mul, mul_assoc]

/-- Let `D` split `S` over `S₀` and fix g ∈ G E s. There are C and B such that for all f in the data
space 𝒮(Hom(S,T)) and all h ∈ G E s', the sum over rational n' × p matrices x of
|θ((ω_{a,b}(g,h)f)[x])| (`D.thetaTerm T a b f g x h`, with f[x] the slice of f over the maps sending
`D.k` to x) is at most |C| ‖f‖ ht(h)^B in [0, ∞]. Here ht = `T.height` is 1 over the first minimum,
cut off at 1, of T moved by h. -/
lemma exists_tsum_thetaTerm_le :
    ∃ (C : ℝ) (B : ℕ), ∀ (f : 𝒮 (S.hom T)) (h : G E s'),
      ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x h‖ₑ ≤
        ENNReal.ofReal (|C| * ‖f‖ * T.height h ^ B) := by
  -- Move h by a rational δ to where ω is bounded by a power of the height; the terms are only
  -- permuted (`thetaTerm_ratEmbed_mul`), and the norms of the slices of the moved datum `F` have
  -- sum at most M ‖F‖.
  obtain ⟨C, B, hC, h_reduce⟩ := exists_mem_norm_pairWeil_le_mul_height_pow S T a b g
  obtain ⟨M, hM⟩ := (D.homSource T).tsum_enorm_slice_le
  refine ⟨‖θ (S₀.hom T)‖ * M * C, B, fun f h ↦ ?_⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := h_reduce h
  let d : Matrix n' n' E := δ.val.val
  set F : 𝒮 (S.hom T) := pairWeil S T a b (g, T.ratEmbed δ * h) f
  have h_inj : (fun x : Matrix n' p E ↦ Function.uncurry (d * x)).Injective :=
    Function.uncurry_injective.comp (mul_right_injective_of_invertible d)
  calc ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x h‖ₑ
    _ ≤ ∑' x : Matrix n' p E, ‖θ (S₀.hom T)‖ₑ *
          ‖(D.homSource T).slice (toAdele ∘ Function.uncurry (d * x)) F‖ₑ := by
      gcongr with x
      grw [← thetaTerm_ratEmbed_mul (γ := δ), thetaTerm, homSlice_eq_slice, le_opENorm]
      rfl
    _ ≤ ‖θ (S₀.hom T)‖ₑ * (M * ‖F‖ₑ) := by
      grw [ENNReal.tsum_mul_left, tsum_comp_le_tsum_of_injective h_inj
        fun y : n' × p → E ↦ ‖(D.homSource T).slice (toAdele ∘ y) F‖ₑ, hM]
    _ ≤ ENNReal.ofReal (|‖θ (S₀.hom T)‖ * M * C| * ‖f‖ * T.height h ^ B) := by
      -- `‖F‖ ≤ ‖ω(g, δh)‖ ‖f‖`, and `‖ω(g, δh)‖ ≤ C ht(h) ^ B` by the choice of `δ`
      grw [abs_of_nonneg (show 0 ≤ ‖θ (S₀.hom T)‖ * M * C by positivity), mul_right_comm _ C,
        mul_assoc _ C, ← hδ, le_opENorm]
      simp [mul_assoc, mul_comm ‖f‖ₑ]

/-- If a rational map `y` from `S` to `T` kills the isotropic frame `D.k`, its Heisenberg operator
does not change the theta functional of the term (`homSlice`) of a rational matrix `x`. -/
lemma theta_homSlice_rho_ratMap {y : Matrix n' n E} (hy : y * D.k = 0) :
    θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele)
        (ϱ (S.hom T) (matrixToVec (T.ratMap S y)) f)) =
      θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) f) := by
  -- By `homSlice_rho` the operator acts on the term through the rational map `y * D.i`, which
  -- `θ` does not see, and the value of the additive character at a rational point, which is `1`.
  have h_k : T.ratMap S y * D.kAdelic = 0 := by
    rw [kAdelic, ratMap_mul_toAdele, hy, Matrix.map_zero _ (map_zero toAdele), Matrix.mul_zero]
  have h_i : matrixToVec (T.ratMap S y * D.iAdelic) =
      (S₀.hom T).vecAtPoint (matrixToVec (y * D.i)) := by
    rw [iAdelic, ratMap_mul_ratMap, vecAtPoint_hom]
  have h_rat : ((T.x⁻¹.val * (y * D.l).map toAdele)ᴴ * stdForm E s' *
      (T.x⁻¹.val * x.map toAdele + T.x⁻¹.val * x.map toAdele)).trace =
        toAdele (2 * ((y * D.l)ᴴ * T.J * x).trace) := by
    rw [Matrix.mul_add, gram_at_point_eq_map, trace_add, ← AddMonoidHom.map_trace, two_mul, map_add]
  rw [homSlice_rho, h_k, lAdelic, ratMap_mul_toAdele, h_i, add_zero, add_zero, h_rat, ← map_mul,
    stdAddChar_toAdele]
  simp [theta_apply, rho_apply, apply_vecAtPoint]

/-- The rational maps `z (c • (D.k | D.i))ᴴ S.J` kill the isotropic frame `D.k`, so their Heisenberg
operators do not change the theta functional of the term of a rational matrix `x`. -/
lemma theta_homSlice_rho_ratMap_frame (c : E) (z : Matrix n' (p ⊕ n₀) E) :
    θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele)
        (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * (c • D.k.fromCols D.i)ᴴ * S.J))) f)) =
      θ (S₀.hom T) (D.homSlice T (T.x⁻¹.val * x.map toAdele) f) := by
  have h_orth : (D.k.fromCols D.i)ᴴ * S.J * D.k = 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul, D.gram_kk,
      D.gram_ik, fromRows_zero]
  refine D.theta_homSlice_rho_ratMap T f x ?_
  rw [conjTranspose_smul, Matrix.mul_assoc z, Matrix.mul_assoc z, Matrix.smul_mul, Matrix.smul_mul,
    h_orth, smul_zero, Matrix.mul_zero]

omit [WeilData E] in
/-- A multiple of a rational matrix `c` by a nonzero integer has its columns in
`(S.move g).latticeBall Z` for some Z: their coordinates at the point of S moved by g are integral
at the finite places and of norm ≤ Z at the infinite places. -/
lemma _root_.New.Space.exists_smul_col_mem_latticeBall {q : Type} [Fintype q] (c : Matrix n q E) :
    ∃ (d : ℕ) (Z : ℝ), d ≠ 0 ∧ ∀ j : q, ((d : E) • c).col j ∈ (S.move g).latticeBall Z := by
  obtain ⟨d, hd, h_int⟩ :=
    exists_forall_mul_mem_Ô fun i : n × q ↦ (S.coordMatrix g c i.1 i.2).2
  let len (j : q) : EuclideanSpace ℂ (NumberField.InfinitePlace E × n) :=
    (S.move g).archCoords (((d : E) • c).col j)
  refine ⟨d, ‖len‖, hd, fun j ↦ ⟨fun i ↦ ?_, norm_le_pi_norm len j⟩⟩
  have h_entry : (S.move g).vecAtPoint ((d : E) • c.col j) i = d * S.coordMatrix g c i j := by
    rw [LinearMap.map_smulₛₗ, vecAtPoint_move, map_natCast]
    rfl
  change ((S.move g).vecAtPoint ((d : E) • c.col j) i).2 ∈ Ô E
  rw [h_entry]
  exact h_int (i, j)
omit [WeilData E] in
/-- If a nonzero rational column `x` of `T` is paired with a finite adelic map `y` whose restriction
to the columns of `c` at `g` is right invertible after a ring map `φ`, then the pairing (finite part
of `T.coordMatrix k x`)ᴴ · y · (finite part of `S.coordMatrix g (d • c)`) is nonzero for every
nonzero natural `d`. -/
lemma _root_.New.Space.coordMatrix_mul_natCast_smul_ne_zero {q : Type} [Fintype q] [DecidableEq q]
    {R : Type*} [CommRing R] [Nontrivial R] (φ : 𝔸f E →+* R) {x : Matrix n' Unit E} (hx : x ≠ 0)
    (k : G E s') {g : G E s} {c : Matrix n q E} {d : ℕ} (hd : d ≠ 0) {y : n' × n → 𝔸f E}
    (hy : HasLeftInv ((vecToMatrix y * (S.coordMatrix g c).map Prod.snd).map φ)ᵀ) :
    ((T.coordMatrix k x).map Prod.snd)ᴴ *
      (vecToMatrix y * (S.coordMatrix g ((d : E) • c)).map Prod.snd) ≠ 0 := by
  have h_smul : (S.coordMatrix g ((d : E) • c)).map Prod.snd =
      (d : 𝔸f E) • (S.coordMatrix g c).map Prod.snd := by
    simp [coordMatrix, Nat.cast_smul_eq_nsmul, Matrix.map_smul]
  rw [h_smul, Matrix.mul_smul, Matrix.mul_smul, Ne, (isUnit_natCast_finAdele hd).smul_eq_zero]
  simpa using T.coordMatrix_mul_ne_zero hx 1 hy


/-- Let `D` split `S` over `S₀`, let `Ψ` be Schwartz–Bruhat above a set `P` of finite places
disjoint from its conjugate, and let `v` be a Fock vector whose moments `fockMoment N v` are all
finite. Suppose that for every y with Ψ y ≠ 0, the product y·c becomes right invertible after a ring
map `φ` from the finite adeles to a nonzero ring, where c is the finite part of the coordinates
g⁻¹x_S⁻¹(k | i) (x_S the point of S) of the frame `(D.k | D.i)` spanning the orthogonal complement
of `D.k`. Then for f = v ⊗ Ψ ⊗ vac = ∫ v(y) ϱ(y)(Ψ⊗ e) dy, with e the vacuum of 𝒮(Hom(S,T)), the sum
over rational n' × p matrices x of |θ((ω_{a,b}(g,k)f)[x])| (`thetaTerm`, f[x] the slice of f over
the maps sending `D.k` to x) is bounded uniformly in k ∈ G E s'. -/
lemma exists_tsum_thetaTerm_schrodingerOp_le {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    {v : Fock.fockSpace (realSigns E (homSigns s s'))} {R : Type*} [CommRing R] [Nontrivial R]
    (φ : 𝔸f E →+* R) (hv : Exchange.IsSchwartzVector v) {g : G E s}
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 →
      HasLeftInv ((vecToMatrix y * (S.coordMatrix g (D.k.fromCols D.i)).map Prod.snd).map φ)ᵀ) :
    ∃ C : NNReal, ∀ k : G E s',
      ∑' x : Matrix n' p E, ‖D.thetaTerm T a b
        (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T)))) g x k‖ₑ ≤ C := by
  -- A sum over finitely many `x` is the value of a functional `ℓ = ∑ u_x θ(·[x])` with phases
  -- `u_x`. The decay estimate `exists_norm_pairWeil_schrodingerOp_mul_pow_le`, with `N = 0`,
  -- `ρ = 1` and `H` the height of `k`, turns the bound `|C| ‖f‖ H ^ B` for `ℓ ∘ ω` into a bound
  -- free of `H` at the datum `F`.
  obtain ⟨C, B, h_sum⟩ : ∃ (C : ℝ) (B : ℕ), ∀ (f : 𝒮 (S.hom T)) (k : G E s'),
      ∑' x : Matrix n' p E, ‖D.thetaTerm T a b f g x k‖ₑ ≤
        ENNReal.ofReal (|C| * ‖f‖ * T.height k ^ B) := D.exists_tsum_thetaTerm_le T a b g
  have h_phases (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) = u * z := exists_norm_eq_mul_self z
  choose u hu_norm hu_mul using h_phases
  obtain ⟨d, Z, hd, h_col⟩ : ∃ (d : ℕ) (Z : ℝ), d ≠ 0 ∧ ∀ j : p ⊕ n₀,
      ((d : E) • D.k.fromCols D.i).col j ∈ (S.move g).latticeBall Z :=
    exists_smul_col_mem_latticeBall g (D.k.fromCols D.i)
  set F : 𝒮 (S.hom T) := integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T)))
  obtain ⟨K, h_bound⟩ : ∃ K : ℝ, ∀ (k : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ),
      (∀ f : 𝒮 (S.hom T), ‖ℓ (pairWeil S T a b (g, k) f)‖ ≤ |C| * ‖f‖ * T.height k ^ B) →
      (2 < T.height k → ∃ (x : Matrix n' Unit E) (c : Matrix n (p ⊕ n₀) E) (r r' : ℝ),
        IsShortPair g k ℓ Ψ x c r r' (Z * (2 / T.height k))) →
      ‖ℓ (pairWeil S T a b (g, k) F)‖ ≤ K := by
    obtain ⟨K, h_decay⟩ := exists_norm_pairWeil_schrodingerOp_mul_pow_le (p := Unit) (q := p ⊕ n₀)
      (S := S) (T := T)
      (Ψ := Ψ) a b hP vacElem_mem_finitePart 0 B |C| Z
    refine ⟨K * (Fock.fockMoment (0 + B) v).toReal, fun k ℓ hℓ h_ex ↦ ?_⟩
    simpa using h_decay v g k ℓ 1 (T.height k) (hv (0 + B)) le_rfl (height_pos k)
      (by simpa using hℓ) (by simpa using h_ex)
  refine ⟨K.toNNReal, fun k ↦ tsum_le_of_sum_le' bot_le fun t ↦ ?_⟩
  let ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ := ∑ x ∈ t, u (D.thetaTerm T a b F g x k) •
    θ (S₀.hom T) ∘L D.homSlice T (T.x⁻¹.val * x.map toAdele)
  have h_apply (f : 𝒮 (S.hom T)) : ℓ (pairWeil S T a b (g, k) f) =
      ∑ x ∈ t, u (D.thetaTerm T a b F g x k) * D.thetaTerm T a b f g x k := by
    simp [ℓ, thetaTerm]
  have h_sum_eq (f : 𝒮 (S.hom T)) : ∑ x ∈ t, ‖D.thetaTerm T a b f g x k‖ₑ =
      ENNReal.ofReal (∑ x ∈ t, ‖D.thetaTerm T a b f g x k‖) := by simp [ofReal_sum_of_nonneg]
  have h_growth (f : 𝒮 (S.hom T)) :
      ‖ℓ (pairWeil S T a b (g, k) f)‖ ≤ |C| * ‖f‖ * T.height k ^ B := by
    rw [h_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, hu_norm, one_mul]
    rw [← ofReal_le_ofReal_iff (by bound [T.height_pos k]), ← h_sum_eq]
    exact (ENNReal.sum_le_tsum t).trans (h_sum f k)
  have h_inv (z : Matrix n' (p ⊕ n₀) E) (f : 𝒮 (S.hom T)) :
      ℓ (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * ((d : E) • D.k.fromCols D.i)ᴴ * S.J))) f) =
        ℓ f := by
    simp only [ℓ, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      theta_homSlice_rho_ratMap_frame]
  -- For `H > 2` the lattice at `k` has a short isotropic vector `x ≠ 0`; by the support condition
  -- it pairs non-trivially with the columns of the frame.
  have h_pair (h_ht : 2 < T.height k) :
      ∃ (x : Matrix n' Unit E) (c : Matrix n (p ⊕ n₀) E) (r r' : ℝ),
        IsShortPair g k ℓ Ψ x c r r' (Z * (2 / T.height k)) := by
    obtain ⟨x, hx_ne, hx_iso, hx_short⟩ : ∃ x : Matrix n' Unit E, x ≠ 0 ∧ xᴴ * T.J * x = 0 ∧
        ∀ j : Unit, x.col j ∈ (T.move k).latticeBall (2 / T.height k) :=
      T.exists_short_isotropic h_ht
    exact ⟨x, (d : E) • D.k.fromCols D.i, 2 / T.height k, Z,
      { short_target := hx_short
        short_source := h_col
        mul_le := (mul_comm _ _).le
        isotropic := .inl hx_iso
        invariant := h_inv
        ne_zero_or_mean_eq_zero := .inl fun y hy ↦
          coordMatrix_mul_natCast_smul_ne_zero T φ hx_ne k hd (h_supp y hy) }⟩
  have h_phase : ℓ (pairWeil S T a b (g, k) F) = (∑ x ∈ t, ‖D.thetaTerm T a b F g x k‖ : ℝ) := by
    simp only [h_apply, ← hu_mul, Complex.ofReal_sum]
  calc ∑ x ∈ t, ‖D.thetaTerm T a b F g x k‖ₑ
    _ = ENNReal.ofReal ‖ℓ (pairWeil S T a b (g, k) F)‖ := by
      rw [h_sum_eq, h_phase, Complex.norm_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal K := ofReal_le_ofReal (h_bound k ℓ h_growth h_pair)

/-- Let `D` split `S` over `S₀`, let `Ψ` be Schwartz–Bruhat above a set `P` of finite places
disjoint from its conjugate, and let `v` be a Fock vector whose moments `fockMoment N v` are all
finite. Suppose that whenever Ψ(y) ≠ 0, the product y·c becomes right invertible under a ring map φ:
𝔸_f → R ≠ 0, where c is the finite part of the coordinates g⁻¹x_S⁻¹(k | i) of the frame
`(D.k | D.i)`. Then for f = v ⊗ Ψ ⊗ vac = ∫ v(y) ϱ(y)(Ψ⊗ e) dy (e the vacuum of 𝒮(Hom(S,T))), the
function h ↦ ∑_ξ |θ((ω_{a,b}(g,h)f)[ξ])| has finite integral over the adelic quotient of U(T)
(`HasIntegrableTerms`), with ξ over rational n' × p matrices and f[ξ] the slice of f over the maps
sending `D.k` to ξ. -/
lemma hasIntegrableTerms_integrated_schrodingerOp {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    {v : Fock.fockSpace (realSigns E (homSigns s s'))} {R : Type*} [CommRing R] [Nontrivial R]
    (φ : 𝔸f E →+* R) (hv : Exchange.IsSchwartzVector v) {g : G E s}
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 →
      HasLeftInv ((vecToMatrix y * (S.coordMatrix g (D.k.fromCols D.i)).map Prod.snd).map φ)ᵀ) :
    D.HasIntegrableTerms T a b (integrated (S.hom T) v
      (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
      g := by
  -- The integrand is bounded and the measure is finite.
  obtain ⟨C, h_le⟩ := D.exists_tsum_thetaTerm_schrodingerOp_le T a b hP hΨ φ hv h_supp
  exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
    ⟨C, fun k ↦ by simpa only [mul_one] using h_le k⟩

end New.Space.Splitting

/-!
## The theta integral: group actions, linearity and automorphy

`New.Exchange.IsSchwartzVector v` says that all moments of the Fock vector `v` are finite.
`New.schwartzBruhat U` is the space of locally constant functions with compact support that vanish
outside `U`.
-/

namespace New.Exchange

open Matrix MeasureTheory Space CompactlyCoherentSpace

variable {E : Type} {n n' : Type} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s) (T : Space E n' s')
  -- `v` is the real part of a datum: a vector of the Fock model of `Hom(S, T)` at the real places
  {v : Fock.fockSpace (realSigns E (homSigns s s'))} [SemilocalField F]
  {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ} {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)}
  (𝔠 : SplitTameChar E μ)

section

omit [WeilData E]

/-- The components at `P` of the matrix of `g`, entry by entry, form `atPlaces P g`. -/
lemma map_evalPlaces_eq_atPlaces {P : Finset (FinPlace E)} (g : Gf E n) :
    g.val.val.map (evalPlaces P) = (atPlaces P g).val :=
  rfl

/-- The components at `P` of the conjugate transpose of `g` are those of `g⁻¹`. -/
lemma transpose_map_star_eq_atPlaces_inv {P : Finset (FinPlace E)} (g : Gf E n) :
    (g.val.val.map ((evalPlaces P).comp (starRingEnd (𝔸f E))))ᵀ = (atPlaces P g⁻¹).val := by
  have h_inv : g⁻¹.val.val = g.val.valᴴ := New.U.inv_val_eq_conjTranspose g
  rw [← map_evalPlaces_eq_atPlaces, h_inv]
  rfl

/-- The components at `P` of the conjugate transpose of `g` are those of `g⁻¹`. The components of
`g` at `P` form `atPlaces P g`. -/
lemma atPlaces_star {P : Finset (FinPlace E)} (g : Gf E n) :
    (g.val.val.map ((evalPlaces P).comp (starRingEnd (𝔸f E))))ᵀ = (atPlaces P g⁻¹).val ∧
    g.val.val.map (evalPlaces P) = (atPlaces P g).val :=
  ⟨transpose_map_star_eq_atPlaces_inv g, map_evalPlaces_eq_atPlaces g⟩

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
/-- If `π` reads the components at `A` and `φ` is locally constant of compact support and
vanishes outside `U`, then `y ↦ φ (π y)` is Schwartz–Bruhat above `A`. -/
lemma ReadsAt.isSchwartzBruhat (h_read : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U) :
    IsSchwartzBruhat A fun x : n' × n → 𝔸f E ↦ φ ((vecToMatrix x).map π) := by
  obtain ⟨-, -, hπ, σ, hσ, h_section, h_idem⟩ := h_read
  -- The compact set is the image of `tsupport φ` under the section `σ`, entry by entry.
  refine ⟨fun x ↦ ?_, hφ.1.comp_continuous (by continuity),
    (fun y ↦ σ ∘ matrixToVec y) '' tsupport φ,
    hφ.2.1.image (by fun_prop [matrixToVec]), fun x hx ↦ ?_⟩
  · -- `π (idem A * a) = π (σ (π a)) = π a`.
    simp [vecToMatrix, Matrix.map, ← h_idem, h_section]
  · exact ⟨(vecToMatrix x).map π, subset_closure hx, funext fun p ↦ h_idem (x p)⟩

end

/-! ### A growth bound, and linearity of the theta integral -/

/-- The theta integral over [U(T)] of the datum `localDatum` with real part `v`, the function `Φ`
at the ramified places `𝔠.ramifiedPlaces` of the split tame character `𝔠`, and the vacuum elsewhere;
both characters are `rankTwist 𝔠.character⁻¹ n`, that is ν⁻¹υ^⌊n/2⌋ with n = rk S and υ restricted
to the norm-one ideles. -/
noncomputable abbrev thetaLarge
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s'))))
    (Φ : Matrix n' n (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral S T (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
    (localDatum S T v Φ 𝔠.readsAt)

/-- There are B and C with |θ^{S,T}_{α,β}(f)(g,h)| ≤ C·ht(g)^B for all characters α, β and all
g, h: polynomial growth in g, uniformly in h. -/
def IsTargetBounded (f : 𝒮 (S.hom T)) : Prop :=
  ∃ (B : ℕ) (C : ℝ), ∀ (α β : AutChar E) (g : G E s) (h : G E s'),
    ‖pairTheta S T α β f (g, h)‖ ≤ C * S.height g ^ B

/-- On the data that satisfy `New.Exchange.IsTargetBounded` the theta integral agrees with a linear
map. -/
lemma exists_linear_thetaIntegral (α β : AutChar E) :
    ∃ Λ : 𝒮 (S.hom T) →ₗ[ℂ] G E s → ℂ, ∀ {f : 𝒮 (S.hom T)}, IsTargetBounded S T f →
      Λ f = thetaIntegral S T α β f := by
  -- Integration is linear on the subspace of integrable functions; extend it to a linear form
  -- `I` on all functions and apply `I` to the kernel, which is linear in `f`.
  let L : Submodule ℂ (G E s' → ℂ) := .ofLinearComb {u | Integrable u T.quotMeasure}
    ⟨0, integrable_zero (G E s') ℂ T.quotMeasure⟩ fun _ hu _ hv a b ↦ (hu.smul a).add (hv.smul b)
  let int : L →ₗ[ℂ] ℂ :=
    { toFun u := ∫ h, (u : G E s' → ℂ) h ∂T.quotMeasure
      map_add' u v := integral_add u.property v.property
      map_smul' c u := integral_smul c (u : G E s' → ℂ) }
  obtain ⟨I, hI⟩ := int.exists_extend
  use .pi fun g ↦ I ∘ₗ .pi fun h ↦ θ (S.hom T) ∘L pairWeil S T α β (g, h)
  intro f ⟨B, C, h_bound⟩
  funext g
  -- under `IsTargetBounded S T f` the kernel is bounded in `h`, hence integrable
  have h_int : Integrable (fun h ↦ pairTheta S T α β f (g, h)) T.quotMeasure :=
    .of_bound (by fun_prop) _ (.of_forall (h_bound α β g))
  exact LinearMap.congr_fun hI ⟨_, h_int⟩

/-- The product of the local fields at the nonempty set `𝔠.ramifiedPlaces` is nontrivial. -/
instance : Nontrivial (LocProd 𝔠.ramifiedPlaces) := Pi.nontrivial_at 𝔠.nonempty.coe_sort.some

variable {S T} {α β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

/-! ### The action of the two unitary groups -/

/-- Let `π` read the components at `A` and `φ` be locally constant of compact support. The datum
`localDatum S T v φ r` has real part `v`, finite part `y ↦ φ (π y)` at the places of `A` and the
vacuum elsewhere. A pair `(g, h)` of finite elements that stabilise the standard lattices moves
`φ` to `x ↦ φ (π(h⁻¹) * x * π(g))`, up to the scalar `α(det h) · β(det g)⁻¹`. -/
lemma ReadsAt.pairWeil_localDatum_of_mem_stdLevel (r : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U)
    (hg : g ∈ stdLevel E n) (hh : h ∈ stdLevel E n') :
    pairWeil S T α β (g, h) (localDatum S T v φ r) =
      (α.val (detFin s' h) * (β.val (detFin s g))⁻¹).val •
        localDatum S T v (fun x : Matrix n' n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π))
          r := by
  -- An integral pair moves the function `φ` and the vacuum together
  -- (`pairWeil_schrodingerOp_of_mem`), and it acts on the vacuum by the stated scalar
  -- (`pairWeil_eq_smul_of_projOn_eq`); `π` is multiplicative on matrices.
  simp [pairWeil_schrodingerOp_of_mem r.disjoint_star (hΨ := r.isSchwartzBruhat hφ),
    pairWeil_eq_smul_of_projOn_eq ⊤, hg, hh]

/-- Acting on the datum by a pair `p` translates the theta integral on the right by `p.1`; the
component `p.2` in the group integrated over has no effect. -/
lemma thetaIntegral_pairWeil (p : G E s × G E s') (g : G E s) :
    thetaIntegral S T α β (pairWeil S T α β p f) g = thetaIntegral S T α β f (g * p.1) := by
  -- `thetaIntegral` is the lift of the constant function `1` for the kernel with its two groups
  -- swapped; `lift_equivariant` moves `p.1` to the argument, and translating `1` by `p.2` changes
  -- nothing.
  have h_lift :
      lift (pairThetaKer S T α β).swap f (fun _ : G E s' ↦ 1) (g * p.1) =
        lift (pairThetaKer S T α β).swap (pairWeil S T α β (p.1, p.2) f) (fun _ : G E s' ↦ 1) g :=
    (pairThetaKer S T α β).swap.lift_equivariant (isAutomorphic_const T 1) f p.2 p.1 g
  simpa [lift, thetaIntegral, pairTheta] using h_lift.symm

/-! ### Automorphy, and data that satisfy the growth bound -/

/-- Under `New.Exchange.IsTargetBounded` the theta integral is continuous and left invariant under
the rational points. -/
lemma IsTargetBounded.isAutFunction_thetaIntegral (hf : IsTargetBounded S T f) :
    IsAutFunction S (thetaIntegral S T α β f) := by
  obtain ⟨B, C, h_bound⟩ := hf
  refine ⟨isCoherentWith.continuous_iff.mpr fun K hK ↦ ?_, fun γ hγ g ↦ ?_⟩
  · -- on a compact set `K` the kernel is bounded by a constant: dominated convergence
    obtain ⟨D, hD⟩ := S.exists_mul_height_pow_le hK C
    have h_dom (g : G E s) (hg : g ∈ K) (h : G E s') : ‖pairTheta S T α β f (g, h)‖ ≤ D :=
      (h_bound α β g h).trans (hD g 1 (one_mem _) (by simpa using hg))
    exact continuousOn_of_dominated (by fun_prop) (fun g hg ↦ .of_forall (h_dom g hg))
      (integrable_const D) (.of_forall (by fun_prop))
  · -- the kernel itself is left invariant under the rational points
    simp [thetaIntegral, pairTheta, (pairThetaKer S T α β).theta_rat_mul, hγ]

/-- Let `π` read the components at `A` in a ring `F ≠ 0`. If `v` has all moments finite and `φ` is
locally constant of compact support and vanishes off the right invertible matrices, then the datum
`localDatum S T v φ r` (real part `v`, `y ↦ φ (π y)` at `A`, the vacuum elsewhere) satisfies
`New.Exchange.IsTargetBounded`. -/
lemma ReadsAt.isTargetBounded (r : ReadsAt A π) [Nontrivial F] (hv : IsSchwartzVector v)
    (hφ : φ ∈ schwartzBruhat {x : Matrix n' n F | HasLeftInv xᵀ}) :
    IsTargetBounded S T (localDatum S T v φ r) := by
  -- `pairTheta_decay_of_onto` bounds `‖θ (g, h)‖ * height h ^ N` by
  -- `C * fockMoment M v * height g ^ B`; take `N = 0` and the trivial characters.
  have h_onto (y : n' × n → 𝔸f E) (hy : φ ((vecToMatrix y).map π) ≠ 0) :
      HasLeftInv ((vecToMatrix y).map π)ᵀ :=
    hφ.2.2 hy
  obtain ⟨B, M, C, h_decay⟩ :=
    pairTheta_decay_of_onto S T 1 1 π r.disjoint_star (r.isSchwartzBruhat hφ) h_onto 0
  refine ⟨B, C * (Fock.fockMoment M v).toReal, fun α β g h ↦ ?_⟩
  -- The characters only contribute a factor of modulus one to the kernel.
  simpa [pairWeil, pairTheta, Circle.norm_coe] using h_decay v g h (hv M)

end New.Exchange

end GrhPort6
