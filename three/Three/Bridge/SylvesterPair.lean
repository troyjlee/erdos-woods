import Three.Bridge.SylvesterShift

/-!
# Selecting two generators for the Sylvester determinant

Over the fraction field, the ideal of all derivatives contains a
nonzero constant. A generic linear combination therefore avoids all
roots of any one nonzero member. The coefficients in the linear
combination can already be chosen in the original infinite field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three.Bridge.Resultant
open Polynomial

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A]

omit [IsDomain A] in
private theorem avoid {L : Type} [Field L] (U : Submodule K A)
    (ev : L → A →+* L) (c : K →+* L)
    (constant : ∀ z k, ev z (algebraMap K A k) = c k)
    (good : ∀ z, ∃ h ∈ U, ev z h ≠ 0)
    (s : Finset L) : ∃ h ∈ U, ∀ z ∈ s, ev z h ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert z s hz ih =>
    obtain ⟨h,hu,hg⟩ := ih
    obtain ⟨f,fu,fz⟩ := good z
    obtain ⟨_, ⟨k,rfl⟩, hk⟩ :=
      (Set.infinite_range_of_injective c.injective).exists_notMem_finset
        ((insert z s).image fun t => ev t h / ev t f)
    refine ⟨h - k • f, U.sub_mem hu (U.smul_mem k fu), ?_⟩
    intro t ht bad
    rw [Algebra.smul_def,map_sub,map_mul,constant,sub_eq_zero] at bad
    by_cases hf : ev t f = 0
    · rw [hf,mul_zero] at bad
      rcases Finset.mem_insert.mp ht with rfl | mem
      · exact fz hf
      · exact hg t mem bad
    · exact hk (Finset.mem_image.mpr ⟨t,ht,(div_eq_iff hf).mpr bad⟩)

theorem select (U : Submodule K A) (φ : A →+* A[X])
    (const : ∀ k, φ (algebraMap K A k) = C (algebraMap K A k))
    (base : ∃ h ∈ Ideal.span (U : Set A), h ≠ 0 ∧ φ h = C h)
    {γ : ℕ} (bounded : ∀ h ∈ U, (φ h).natDegree ≤ γ)
    {q : A} (hq : q ∈ U) (hne : φ q ≠ 0) :
    ∃ f ∈ U, ∃ g ∈ U, φ f ≠ 0 ∧ (φ g).natDegree ≤ (φ f).natDegree ∧
      resultant (φ f) (φ g) (φ f).natDegree (φ f).natDegree ≠ 0 := by
  classical
  let b := fun j => ∃ f ∈ U, φ f ≠ 0 ∧ (φ f).natDegree = j
  obtain ⟨f,hf,fn,deg⟩ : b (Nat.findGreatest b γ) :=
    Nat.findGreatest_spec (bounded q hq) (show b _ from ⟨q,hq,hne,rfl⟩)
  let ev := fun z => (evalRingHom z).comp ((mapRingHom (into A)).comp φ)
  let c := (into A).comp (algebraMap K A)
  have constant (z : FieldOf A) (k : K) : ev z (algebraMap K A k) = c k := by
    simp [ev,c,const]
  have good (z : FieldOf A) : ∃ h ∈ U, ev z h ≠ 0 := by
    by_contra! bad
    have ker : Ideal.span (U : Set A) ≤ RingHom.ker (ev z) :=
      Ideal.span_le.mpr fun h hh => RingHom.mem_ker.mpr (bad h hh)
    obtain ⟨r,hr,ne,eq⟩ := base
    have zero := RingHom.mem_ker.mp (ker hr)
    have : into A r = 0 := by simpa [ev,eq] using zero
    exact ne (into_inj (this.trans (map_zero _).symm))
  obtain ⟨g,hg,nz⟩ := avoid U ev c constant good ((φ f).map (into A)).roots.toFinset
  have le : (φ g).natDegree ≤ (φ f).natDegree := by
    by_cases bad : φ g = 0
    · simp [bad]
    · rw [deg]
      exact Nat.le_findGreatest (bounded g hg) ⟨g,hg,bad,rfl⟩
  refine ⟨f,hf,g,hg,fn,le,fun bad => ?_⟩
  have deg' := natDegree_map_eq_of_injective into_inj (φ f)
  have pos := resultant_eq_prod_eval ((φ f).map (into A))
    ((φ g).map (into A)) (φ f).natDegree (natDegree_map_le.trans le)
    (IsAlgClosed.splits _)
  rw [deg',resultant_map_map,bad,map_zero] at pos
  apply (mul_ne_zero _ _ pos.symm)
  · apply pow_ne_zero
    rw [leadingCoeff_map_of_injective into_inj]
    exact fun h => (leadingCoeff_ne_zero.mpr fn) (into_inj (h.trans (map_zero _).symm))
  · apply Multiset.prod_ne_zero
    intro h
    obtain ⟨z,hz,eq⟩ := Multiset.mem_map.mp h
    exact nz z (Multiset.mem_toFinset.mpr hz) eq

end ErdosWoods.Three.Bridge.Resultant
