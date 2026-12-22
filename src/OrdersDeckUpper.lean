import OrdersC3Lower

/-!
# Uniform upper bound for an input tap
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]

variable {s : Shape} {m : ℕ} {η : ℝ}
variable {q : Direction η s I} {hs : s.height ≤ m}

namespace Deck
variable (U : Deck V m)

namespace Wires
variable {U} (g : Wires U q A)


theorem bill (hs : s.height ≤ m) (ht : 0 ≤ t) : (g.tap L t).UB ⊥ (Asymptotic.const u (t*capacity U I)) := by
  let f (v : V) (j : s.Leaf) (x : X) := U.seed v j (g.leaf v j x)
  have typed (v j) : A.Typed (q.sector j) (f v j) := (g.typed v j).post (U.seed v j)
  have h₁ (v : V) := Read.ub_finset_sup (d:=Finset.univ)
    fun (j : s.Leaf) _ => rise (L:=L) (typed v j) ht
  have h₂ := Read.ub_finset_sup (d:=Finset.univ) fun v _ => h₁ v
  simp only [Finset.sup_bot,← map_sum] at h₂
  refine (h₂.mono ?_ le_rfl).weaken (le_of_eq ?_)
  · apply Read.le_iff.mpr
    intro W w hw
    refine World.sees_tap.mpr ⟨hw.assigns,World.at_pi.mpr fun v =>
      World.at_pi.mpr fun j => ?_⟩
    exact (World.sees_tap.mp ((World.sees_finset_sup.mp
      ((World.sees_finset_sup.mp hw).2 v (Finset.mem_univ _))).2 j (Finset.mem_univ _))).2
  · congr 1
    rw [capacity,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [q.same_mass,digits,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
      ← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,s.keys_sum hs,n]
    ring

#print axioms bill
end Wires
end Deck
end ErdosWoods.Comparison.Orders.Tree
