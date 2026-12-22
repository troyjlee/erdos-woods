import OrdersBacklink

/-!
# Capacity remaining above a finite quotient

The low quotient r factors through a finite output p. Remove any
lift of this quotient and retain only the difference at p. Its cost
is bounded without requiring that p be onto.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Fiber
open Real Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {X T G J : Type} [AddCommGroup T] [AddCommGroup G] [AddCommGroup J]
  [Finite X] [Nonempty X] [Finite G] [Finite J]
  {p : T →+ G} {r : T →+ J} {s : J → T}
  {I : Sector} {t u : ℝ}
  {ι : Type} {f : Ultrafilter ι} {L : Series f} {A : Env X}

def rest (p : T →+ G) (r : T →+ J) (s : J → T) (x : T) := p x - p (s (r x))

omit [Finite G] [Finite J] in
theorem read {x y : T} (h : r x = r y)
    (e : rest p r s x = rest p r s y) : p x = p y := by
  simp only [rest,h] at e
  exact sub_left_inj.mp e

omit [Finite G] [Finite J] [Finite X] [Nonempty X] in
theorem injective (hf : ∀ x y, p x = p y → r x = r y) (hs : Function.RightInverse s r)
    (g : X → T) : Function.Injective (fun z : Set.range (rest p r s ∘ g) × J =>
      z.1.val + p (s z.2)) := by
  rintro ⟨⟨_,x,rfl⟩,a⟩ ⟨⟨_,y,rfl⟩,b⟩ h
  simp only [Function.comp_apply,rest] at h
  have e := hf (g x - s (r (g x)) + s a) (g y - s (r (g y)) + s b) (by
    simp only [map_add,map_sub]; exact h)
  simp only [map_add,map_sub,hs _,sub_self,zero_add] at e
  subst b
  exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl

omit [Finite X] [Nonempty X] [Finite J] in
theorem card (hf : ∀ x y, p x = p y → r x = r y) (hs : Function.RightInverse s r)
    (g : X → T) : (Set.range (rest p r s ∘ g)).ncard * Nat.card J ≤ Nat.card G := by
  have h := Nat.card_le_card_of_injective _ (injective hf hs g)
  rwa [Nat.card_prod, Nat.card_coe_set_eq] at h

omit [Finite X] in
theorem remaining (hf : ∀ x y, p x = p y → r x = r y) (hs : Function.RightInverse s r)
    (g : X → T) :
    log (Set.range (rest p r s ∘ g)).ncard ≤ log (Nat.card G) - log (Nat.card J) := by
  have hi : 0 < (Set.range (rest p r s ∘ g)).ncard :=
    (Set.ncard_pos (by toFinite_tac)).mpr (Set.range_nonempty _)
  have hj : 0 < Nat.card J := Nat.card_pos
  rw [le_sub_iff_add_le, ←log_mul]
  · rw [←Nat.cast_mul]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (card hf hs g))
  · positivity
  · positivity

#print axioms remaining
end ErdosWoods.Comparison.Orders.Tree.Fiber
