import SpectralEnvelope

/-!
# Complementary profiles at each step of a scalar sink

Complement the choice of the upper endpoint. The sorted profiles
are unchanged by switching the request at a fixed site. The
additional row still has error at most d, supported on the core.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension
variable {P : Extension X Y ι K d Z}

/-- A profile independent of the choice of a label on a given site. -/
def Fixed (P : Extension X Y ι K d Z) (a : X → ℕ) :=
  ∀ x y, P.site x = P.site y → (x ∈ P.core ↔ y ∈ P.core) →
    P.base x = P.base y → (∀ f i, P.D f x i = P.D f y i) → a x = a y

structure Twin (P : Extension X Y ι K d Z) (a b : X → ℕ) : Prop where
  first : P.Residual a
  second : P.Residual b
  lower : P.Fixed (fun x => min (a x) (b x))
  upper : P.Fixed (fun x => max (a x) (b x))
  near : ∀ x, max (a x) (b x) ≤ min (a x) (b x) + d
  away : ∀ x ∉ P.core, a x = b x

def Pairable (P : Extension X Y ι K d Z) (a : X → ℕ) :=
  ∃ b, P.Twin a b

theorem pairable_of_fixed {a : X → ℕ} (h : P.Residual a) (hf : P.Fixed a) :
    P.Pairable a :=
  ⟨a,h,h,by simpa using hf,by simpa using hf,fun x => by simp,fun _ _ => rfl⟩

namespace Demand
variable (U : P.Demand) (j : ℕ) (i : ι)

def flip : P.Demand := { U with takeHigh := fun x k => ¬U.takeHigh x k }

def outputAt (b : Prop) (x : X) : ℕ :=
  if x ∈ P.core then
    max (P.base x + min (if b then U.H (P.site x) i else U.L (P.site x) i)
      (U.pathAt j (P.site x) i)) (P.base x + U.pathAt (j+1) (P.site x) i)
  else P.base x + P.D (U.pathAt (j+1)) x i

theorem output_eq (x : X) :
    U.trail.residue j x i = U.outputAt j i (U.takeHigh x i) x := by
  by_cases hx : x ∈ P.core
  · change max (U.trail.held j x i) (U.trail.packet j x i) = _
    rw [U.trail.inside hx]
    simp [outputAt,hx,Trail.packet,Trail.model,trail,pick,P.core_eq _ x hx]
  · rw [U.trail.residue_eq,U.trail.exact_outside j i hx,add_zero]
    simp [outputAt,hx,Trail.packet,Trail.model,trail]

theorem output_fixed (b : Prop) : P.Fixed (U.outputAt j i b) := by
  intro x y he hc hb hd
  simp only [outputAt,he,hc,hb,hd]

theorem both (x : X) :
    (U.trail.residue j x i = U.outputAt j i True x ∧
      U.flip.trail.residue j x i = U.outputAt j i False x) ∨
    (U.trail.residue j x i = U.outputAt j i False x ∧
      U.flip.trail.residue j x i = U.outputAt j i True x) := by
  rw [U.output_eq,U.flip.output_eq]
  change (U.outputAt j i (U.takeHigh x i) x = _ ∧
      U.outputAt j i (¬U.takeHigh x i) x = _) ∨
    (U.outputAt j i (U.takeHigh x i) x = _ ∧
      U.outputAt j i (¬U.takeHigh x i) x = _)
  by_cases h : U.takeHigh x i <;> simp [h]

theorem pairable (j : ℕ) (i : ι) : P.Pairable (fun x => U.trail.residue j x i) := by
  refine ⟨fun x => U.flip.trail.residue j x i,U.residual j i,U.flip.residual j i,?_,?_,?_,?_⟩
  · intro x y he hc hb hd
    rcases U.both j i x with h|h <;> rcases U.both j i y with e|e <;>
      simp only [h.1,h.2,e.1,e.2,U.output_fixed j i True x y he hc hb hd,
        U.output_fixed j i False x y he hc hb hd,min_comm]
  · intro x y he hc hb hd
    rcases U.both j i x with h|h <;> rcases U.both j i y with e|e <;>
      simp only [h.1,h.2,e.1,e.2,U.output_fixed j i True x y he hc hb hd,
        U.output_fixed j i False x y he hc hb hd,max_comm]
  · intro x
    have eq : U.flip.trail.packet j x i = U.trail.packet j x i := rfl
    rw [U.trail.residue_eq,U.flip.trail.residue_eq,eq]
    have := U.trail.decrement_le (x:=x) j i
    have := U.flip.trail.decrement_le (x:=x) j i
    omega
  · intro x hx
    rw [U.trail.residue_eq,U.flip.trail.residue_eq,
      U.trail.exact_outside j i hx,U.flip.trail.exact_outside j i hx]
    rfl

theorem last_pairable (i : ι) : P.Pairable (fun x => U.trail.held (2*K) x i) := by
  apply pairable_of_fixed (U.last i)
  intro x y _ _ hb hd
  dsimp only
  rw [U.terminal,U.terminal,hb,hd]

#print axioms pairable
end Demand
end Extension
end ErdosWoods.Comparison.Orders.Filtration
