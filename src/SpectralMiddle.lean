import SpectralVisible

/-!
# Interpolate any finite list of readings supplied at two fixed endpoints
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset Matrix
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X}
  {t h : ℝ} {D : Type} [CommRing D] {U : Reading L E}
variable {V F G : Reading L E}

def Middle (F G U : Reading L E) := Read.Interp (1/2) F G U

theorem Middle.same (hf : U ≤ F) (hg : U ≤ G) : Middle F G U :=
  (Read.interp_refl _ U).mono hf hg le_rfl

theorem Middle.mono (a : Middle F G U) (h : V ≤ U) : Middle F G V :=
  Read.Interp.mono a le_rfl le_rfl h

theorem Middle.both (a : Middle F G U) (b : Middle F G V) : Middle F G (U ⊔ V) :=
  (Read.Interp.sup a b).mono (sup_le le_rfl le_rfl) (sup_le le_rfl le_rfl) le_rfl

theorem Middle.list {J : Type*} (s : Finset J) (R : J → Reading L E)
    (a : ∀ i ∈ s, Middle F G (R i)) : Middle F G (s.sup R) :=
  (Read.interp_finset_sup (d:=s) (R₀:=fun _ => F) (R₁:=fun _ => G) (Rm:=R) a).mono
    (Finset.sup_le fun _ _ => le_rfl) (Finset.sup_le fun _ _ => le_rfl) le_rfl

theorem Middle.tap {Y : Type} {r : X → Y} {a b : ℝ}
    (hf : see L E a r ≤ F) (hg : see L E b r ≤ G) (he : a+b = 2*t) :
    Middle F G (see L E t r) :=
  (see_interp (t:=1/2) (a:=a) (d:=b) (h:=t) L r (by linarith)).mono hf hg le_rfl

theorem Middle.price (a : Middle F G U) :
    U.cost ≤ (1-(1/2:ℝ)) • F.cost + (1/2:ℝ) • G.cost :=
  Read.Interp.cost a (by constructor <;> norm_num)

#print axioms Middle.list

end ErdosWoods.Comparison.Orders.Tree.Polar
