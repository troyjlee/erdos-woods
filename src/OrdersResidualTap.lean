import OrdersResidual

/-!
# Raising a literal test above a fixed prefix

Keep a finite low quotient all the way to the top. The remaining
cost of raising another finite image only pays for its logarithmic
cardinal after subtracting the prefix.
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

theorem increment {g : X → T} (hg : A.Typed I g) (htu : u ≤ t)
    (hf : ∀ x y, p x = p y → r x = r y) (hr : Function.Surjective r) :
    (Read.tap (up t) (fun _ => p ∘ g) : Reading L A).UB
      (Read.tap (up u) (fun _ => g) ⊔ Read.tap (up t) (fun _ => r ∘ g))
      (Asymptotic.const f (I.mass*(t-u)*(log (Nat.card G) - log (Nat.card J)))) := by
  obtain ⟨s,hs⟩ := hr.hasRightInverse
  let e := rest p r s ∘ g
  have he := Read.tap_ub (L:=L) (up t) (up u) (f:=fun _ => e) (A:=fun _ => A)
    (Eventually.of_forall fun _ => hg.post (rest p r s))
  have h₁ : (Read.tap (up t) (fun _ => e) : Reading L A).UB (Read.tap (up u) (fun _ => e))
      (Asymptotic.const f (I.mass*(t-u)*log (Set.range e).ncard)) := by
    simpa [Asymptotic.mk_const,sub_nonneg.mpr htu] using he
  have h₂ := (h₁.sup_right (Read.tap (up t) (fun _ => r ∘ g)))
  apply (h₂.mono _ _).weaken
  · exact Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left (remaining hf hs g)
      (mul_nonneg I.mass_pos.le (sub_nonneg.mpr htu)))
  · refine Read.le_iff.mpr fun W w hw => World.sees_tap.mpr ⟨hw.assigns,?_⟩
    rw [World.sees_sup,World.sees_tap,World.sees_tap] at hw
    exact (hw.1.2.pair hw.2.2).of_factors (.of_forall fun _ _ _ h =>
      read (s:=s) (congrArg Prod.snd h) (congrArg Prod.fst h))
  · apply sup_le_sup _ le_rfl
    refine Read.le_iff.mpr fun W w hw => World.sees_tap.mpr ⟨hw.assigns,?_⟩
    exact (World.sees_tap.mp hw).2.map (fun _ => rest p r s)

#print axioms increment
end ErdosWoods.Comparison.Orders.Tree.Fiber
