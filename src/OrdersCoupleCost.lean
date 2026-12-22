import OrdersCouple

/-!
# Additive input information for composite packets

The new register charge occurs with the same coefficient in the
upper and lower estimates and cancels before the next gate.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}


variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {p : Y → X}

open SectorTap
variable {d : Type} [Finite d] {β : Module.Basis d ℤ (𝓞 K)} {r₀ : b → ℝ}
variable {x : Circuit K b A q₁} {y : Circuit K b B q₂}
variable {m₀ : b → b → b → 𝓞 K} {ha : a.η = η}

theorem couple_source (L : ScaledModel v κ) :
    ((x.source L H).left (fun _ => B) ⊔ (y.source L H).right (fun _ => A)).left
      (fun _ => Env.atom a.mid (Box d r₀)) ≤
      (couple ha x y m₀ β r₀).source L H := by
  unfold source Read.left Read.right
  simp only [Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_tap (.of_forall fun _ => Env.local_snd),
    Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  apply Read.le_iff.mpr
  intro W w h
  obtain ⟨hw,hh⟩ := World.sees_tap.mp h
  refine World.sees_sup.mpr ⟨World.sees_tap.mpr ⟨hw,?_⟩, World.sees_tap.mpr ⟨hw,?_⟩⟩
  · apply hh.of_factors
    refine Eventually.of_forall fun i y z he => funext fun j => funext fun k => ?_
    have e := congrFun (congrFun he (.inl j)) k
    simp only [couple,terminal,Sum.elim_inl,terminal_pull,Function.comp_apply] at e
    exact e
  · apply hh.of_factors
    refine Eventually.of_forall fun i y z he => funext fun j => funext fun k => ?_
    have e := congrFun (congrFun he (.inr j)) k
    simp only [couple,terminal,Sum.elim_inr,terminal_pull,Function.comp_apply] at e
    exact e

def funded (C : Circuit K b A q) (L : ScaledModel v κ) (H : ℝ) :=
  (C.background H).read L ⊔ C.source L H

abbrev pair {A' : Env X} {B' : Env Y} {ι : Type} {w : Ultrafilter ι} {P : Series w}
    (R : Reading P A') (S : Reading P B') : Reading P (A'.prod B') :=
  R.left (fun _ => B') ⊔ S.right (fun _ => A')

theorem couple_funded (L : ScaledModel v κ) :
    Shadow.record (pair (x.funded L H) (y.funded L H))
      (Jets.output a) β (target x y m₀) r₀ H ≤
    (couple ha x y m₀ β r₀).funded L H := by
  have h := couple_source (H:=H) (ha:=ha) (x:=x) (y:=y) (β:=β) (r₀:=r₀) (m₀:=m₀) L
  unfold funded
  rw [couple_background]
  unfold Shadow.record pair Read.left Read.right
  simp only [Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_sup (.of_forall fun _ => Env.local_snd)]
  unfold Read.left Read.right at h
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst)] at h
  refine le_trans ?_ (sup_le_sup_left h _)
  exact le_of_eq (by rw [sup_sup_sup_comm, sup_right_comm])

end Circuit
end ErdosWoods.Comparison.Orders.Tree
