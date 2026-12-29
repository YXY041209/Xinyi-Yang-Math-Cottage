module

public import Determinant.RowResidueSample
public import Determinant.FrozenDeterminantExceptional

@[expose] public section

open Finset
namespace MobiusDeterminant

/-- On each residue class take a determinant maximizing the squared row.
This is a majorant, with no assertion that the real weight is itself periodic. -/
theorem periodic_row_envelope (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ M : ℝ, 0<M ∧ ∀ T D : ℕ, ∃ F : ℕ → ℕ → ℝ, (∀ r n, 0≤F r n) ∧
      (∀ r n, F r n=F r (n%r)) ∧
      (∀ r n, n<T^2 → (frozenRow w n D r)^2 ≤ F r n) ∧
      ∀ r∈Icc 1 T, (∑ n∈range r, F r n)/(r:ℝ) ≤ M*(T:ℝ)^(1+η) := by
  classical
  obtain ⟨B,hB,HB⟩ := frozen_row_residue_sample w hw (η/2) (by positivity)
  refine ⟨B^2,by positivity,?_⟩
  intro T D
  let V := fun r n => (frozenRow w n D r)^2
  have hex (r a : ℕ) : ∃ m : ℕ, (m:ZMod r)=(a:ZMod r) ∧
      ∀ n<T^2, n%r=a → V r n≤V r m := by
    let S := insert a ((range (T^2)).filter (fun n => n%r=a))
    obtain ⟨m,hm,hmax⟩ := exists_max_image S (V r) ⟨a,mem_insert_self ..⟩
    refine ⟨m,?_,fun n hn he => hmax _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hn,he⟩))⟩
    rcases mem_insert.mp hm with he|hm'
    · rw [he]
    · rw [←ZMod.natCast_mod m r,(mem_filter.mp hm').2]
  choose g hg hg' using hex
  let F := fun r n => V r (g r (n%r))
  refine ⟨F,fun _ _ => sq_nonneg _,fun r n => by simp only [F,Nat.mod_mod],
    fun r n hn => hg' r _ n hn rfl,?_⟩
  intro r hr
  obtain ⟨hr0,hrt⟩ := mem_Icc.mp hr
  have hp : 0<(r:ℝ) := by exact_mod_cast hr0
  have ht : 0<(T:ℝ) := hp.trans_le (Nat.cast_le.mpr hrt)
  have hs := HB T r D hr0 hrt (fun n => g r (n%r)) (fun n => (hg r _).trans (ZMod.natCast_mod n r))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [detSample_sq] at h2
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h2
  apply (div_le_iff₀ hp).mpr
  apply h2.trans
  have he : ((T:ℝ)^(η/2))^2=(T:ℝ)^η := by
    rw [←Real.rpow_mul_natCast ht.le]; congr 1; ring
  rw [mul_pow,mul_pow,he,Real.rpow_add ht,Real.rpow_one]
  calc
    _ = B^2*((r:ℝ)*(T:ℝ)^η)*(r:ℝ) := by ring
    _ ≤ _ := by gcongr

end MobiusDeterminant
