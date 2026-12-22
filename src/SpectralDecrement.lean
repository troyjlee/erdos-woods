import SpectralTrail

/-!
# The scalar sink pays for only the decrement at each step

These are exact pointwise identities. The residue differs from
the new extension by at most one step on the core and agrees with
it everywhere else. The sum of all differences is independent of
the number of steps.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] {K d : ℕ}

namespace Trail
variable (T : Trail X ι K d) {x : X} (j : ℕ) (i : ι)

def decrement (x : X) (i : ι) := T.held j x i - T.held (j+1) x i

theorem held_succ : T.held (j+1) x i = min (T.held j x i) (T.packet j x i) := rfl

theorem residue_eq : T.residue j x i = T.packet j x i + T.decrement j x i := by
  change max (T.held j x i) (T.packet j x i) = _
  rw [decrement, held_succ]
  omega

theorem exact_outside (hx : x ∉ T.core) : T.decrement j x i = 0 := by
  rw [decrement,T.outside hx,T.outside hx,Nat.sub_self]

theorem decrement_le : T.decrement j x i ≤ d := by
  by_cases hx : x ∈ T.core
  · obtain ⟨hb,_,_,hh⟩ := T.ordered x hx i
    have hm : T.ext j x i ≤ T.ext (j+1) x i + d := by
      rw [T.agrees _ _ hx,T.agrees _ _ hx]
      exact (change hb hh).2
    rw [decrement,T.inside hx,T.inside hx]
    omega
  · rw [T.exact_outside j i hx]
    exact Nat.zero_le _

theorem total : (∑ k ∈ range j, T.decrement k x i) + T.held j x i = T.input x i := by
  induction j with
  | zero => rw [sum_range_zero,zero_add]; rfl
  | succ j ih =>
    have he := T.held_succ (x:=x) j i
    rw [sum_range_succ,add_assoc,← ih]
    congr 1
    exact Nat.sub_add_cancel (he.le.trans (min_le_left _ _))

theorem total_core (hx : x ∈ T.core) :
    (∑ k ∈ range (2*K), T.decrement k x i) = T.ask x i - T.target x i := by
  have he := T.total (x:=x) (2*K) i
  obtain ⟨_,hl,ha,hh⟩ := T.ordered x hx i
  rw [terminal,model,T.agrees _ _ hx,finish T.positive (hl.trans ha) hh,
    input,ite_eq_left hx] at he
  omega

theorem total_bounded {U : ℕ} (h : ∀ x ∈ T.core, ∀ i, T.high x i ≤ U) :
    (∑ k ∈ range (2*K), T.decrement k x i) ≤ U := by
  by_cases hx : x ∈ T.core
  · rw [T.total_core i hx]
    exact (Nat.sub_le _ _).trans ((T.ordered x hx i).2.2.1.trans (h x hx i))
  · simp [T.exact_outside _ _ hx]

#print axioms total_core
#print axioms decrement_le
end Trail
end ErdosWoods.Comparison.Orders.Filtration
