import SelectedCascadeSignal
/-! Contributions from stages after a column has been frozen. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Aged
open Gate
variable {a : D → ℝ} {A : Setup D} {R : Matrix D D ℂ} {r : ℝ}
  (g : Aged a A R) (d : Damping R r)

def future (a : D → ℝ) (t : ℝ) := (univ.image a).filter (t < ·)

include g d

theorem after (h i) {t : ℝ} (ht : a i < t) :
    A.gate.main (upto a R t) h i = A.gate.main (early a R t) h i +
      echo a A R h (signal a A R h) t i := by
  have he (x) : (A.gate.T *ᵥ cell a R t *ᵥ x) i = (A.gate.T *ᵥ 0) i := by
    apply g.T.apply
    intro j hij
    simp [mulVec,dotProduct,cell,cut,← hij,ht.ne]
  rw [g.step d, Pi.add_apply, Pi.add_apply, he, mulVec_zero, Pi.zero_apply, add_zero]

theorem frozen (h i) :
    A.gate.main R h i = (matC A.L *ᵥ signal a A R h) i +
      ∑ t ∈ future a (a i), echo a A R h (signal a A R h) t i := by
  rw [←g.signal_eq d]
  suffices ∀ (s : Finset ℝ) (b : ℝ), a i ≤ b → future a b = s →
      A.gate.main R h i = A.gate.main (upto a R b) h i +
        ∑ t ∈ s, echo a A R h (signal a A R h) t i from this _ _ le_rfl rfl
  intro s
  induction s using Finset.induction_on_min with
  | empty =>
    intro b _ hb
    have hv : upto a R b = R := by
      ext j k
      have hj : a j ≤ b := by
        by_contra! ht
        have hh : a j ∈ future a b := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), ht⟩
        simp [hb] at hh
      simp [upto,cut,hj]
    rw [hv,sum_empty,add_zero]

  | insert t s f ih =>
    intro b hi hb
    have ht : b < t := (mem_filter.mp ((congrArg (t ∈ ·) hb).mpr (mem_insert_self ..))).2
    have hti := hi.trans_lt ht
    have he : future a t = s := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,htx⟩ := mem_filter.mp h
        have hxb : x ∈ future a b := mem_filter.mpr ⟨hx,ht.trans htx⟩
        rw [hb] at hxb
        exact (mem_insert.mp hxb).resolve_left htx.ne'
      · intro hx
        have hxb : x ∈ future a b := by rw [hb]; exact mem_insert_of_mem hx
        exact mem_filter.mpr ⟨(mem_filter.mp hxb).1,f x hx⟩
    have hv : early a R t = upto a R b := by
      ext j k
      have hj : a j < t ↔ a j ≤ b := by
        refine ⟨fun hj => ?_, fun h => h.trans_lt ht⟩
        by_contra! hy
        have hh : a j ∈ future a b := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), hy⟩
        rw [hb] at hh
        exact (f _ ((mem_insert.mp hh).resolve_left hj.ne)).not_ge hj.le
      simp [early,upto,cut,hj]
    have hn : t ∉ s := fun h => lt_irrefl _ (f _ h)
    rw [ih t hti.le he,g.after d _ i hti,hv,sum_insert hn,add_assoc]
end Aged
#print axioms Aged.frozen
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
