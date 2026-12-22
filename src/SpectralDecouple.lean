import SpectralMiddle

/-!
# Decoupling finite lists of extra readings at the midpoint

A reading of the second alphabet is earned if the midpoint supplies it
with additional information about the first alphabet. The auxiliary
information can depend on the individual reading and is never charged.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  {F G U : Reading L (A.prod B)} {V W : Reading L B}

def Earned (F G : Reading L (A.prod B)) (V : Reading L B) : Prop :=
  ∃ U : Reading L (A.prod B), Middle F G U ∧
    ∃ Z : Reading L A, V.right (fun _ => A) ≤ U ⊔ Z.left (fun _ => B)

namespace Earned

theorem empty : Earned F G ⊥ := by
  refine ⟨⊥,Middle.same bot_le bot_le,⊥,?_⟩
  rw [Read.right,Read.comap_bot (.of_forall fun _ => Env.local_snd)]
  exact bot_le

theorem both (hv : Earned F G V) (hw : Earned F G W) : Earned F G (V ⊔ W) := by
  obtain ⟨R,hr,Z,hz⟩ := hv
  obtain ⟨S,hs,T,ht⟩ := hw
  refine ⟨R ⊔ S,hr.both hs,Z ⊔ T,?_⟩
  rw [Read.right,Read.left,Read.comap_sup (.of_forall fun _ => Env.local_snd),
    Read.comap_sup (.of_forall fun _ => Env.local_fst)]
  exact sup_le (hz.trans (sup_le_sup le_sup_left le_sup_left))
    (ht.trans (sup_le_sup le_sup_right le_sup_right))

theorem list {J : Type*} (s : Finset J) (R : J → Reading L B)
    (h : ∀ i ∈ s, Earned F G (R i)) : Earned F G (s.sup R) := by
  induction s using Finset.induction_on with
  | empty => rw [sup_empty];exact empty
  | @insert j s hn ih =>
    rw [sup_insert]
    exact (h _ (mem_insert_self ..)).both (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem price (hv : Earned F G V) {S : Reading L A} {T : Reading L B}
    (hs : Middle F G (S.left (fun _ => B) ⊔ T.right (fun _ => A))) :
    S.cost + (T ⊔ V).cost ≤ (1-(1/2:ℝ)) • F.cost + (1/2:ℝ) • G.cost := by
  obtain ⟨R,hr,Z,hz⟩ := hv
  refine le_trans ?_ (hs.both hr).price
  refine Read.cost_decouple' (le_trans le_sup_left le_sup_left) Z ?_
  rw [Read.right,Read.comap_sup (.of_forall fun _ => Env.local_snd)]
  exact sup_le (le_trans le_sup_right (le_trans le_sup_left le_sup_left))
    (hz.trans (sup_le_sup le_sup_right le_rfl))

#print axioms price
end Earned

end ErdosWoods.Comparison.Orders.Tree.Polar
