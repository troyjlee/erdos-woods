import SpectralFree

/-!
# Operations available with prescribed packet budgets

Bounds on all four charges survive the existential choice of a
packet presentation. This lets us specify the continuing order using
an extensional equality before composing with the next operation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}

def Available (P : Extension X Y ι K d Z) (c : X → X → ℝ) (A : Scene E X α)
    (B : Scene E X β) (n : ℕ) (u : ℝ) := ∃ F : Recipe A B, Ticket P c F n u

abbrev Sends (P : Extension X Y ι K d Z) (c : X → X → ℝ) (E : Type) [Field E]
    (a : X → ι → ℕ) := Available P c (blank E X) (packets E a)

abbrev Receives (P : Extension X Y ι K d Z) (c : X → X → ℝ) (E : Type) [Field E]
    (a : X → ι → ℕ) := Available P c (packets E a) (blank E X)

namespace Available
variable {a b : X → ι → ℕ} {S : Set X}

theorem mono (h : Available P c A B n u) (hn : n ≤ k) : Available P c A B k u := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,hF.mono hn⟩

theorem serial (h : Available P c A B n u) (g : Available P c B C k v) :
    Available P c A C (n+k) (u+v) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  exact ⟨_,hF.serial hG⟩

theorem combine (up : Bool) (hs : ClosedUnder c S) (he : Separated S a b)
    (hb : Sends P c E b n u) (hr : Receives P c E (leftOver a b up) k v) :
    Available P c (packets E a) (packets E (kept a b up)) (n+k+1) (u+v) := by
  obtain ⟨F,hF⟩ := hb
  obtain ⟨G,hG⟩ := hr
  exact ⟨_,Ticket.combine (up:=up) hF hG (he.free hs)⟩

variable (E) in
theorem send (R : P.Request) (h : R.Edges c) :
    Sends P c E R.wanted (4*K+3) (4*Extension.Request.overhead c P) :=
  ⟨_,R.supply E h⟩

variable (E) in
theorem receive (R : P.Request) (h : R.Edges c) :
    Receives P c E R.wanted (2*K+1) (Extension.Request.overhead c P) :=
  ⟨_,R.drain E h⟩

variable (E c) in
theorem packet (ha : ∀ i, P.Offered (fun x => a x i)) : Sends P c E a K 0 :=
  ⟨_,Ticket.fresh E c a ha⟩

variable (E c) in
theorem zero (ha : ∀ i, P.Pairable (fun x => a x i)) : Receives P c E a 1 0 :=
  ⟨_,Ticket.residual E c a ha⟩

#print axioms combine
end Available
end ErdosWoods.Comparison.Orders.Filtration
