import OrdersCircuitTree
import OrdersShadowCharge

/-!
# Pullback of local multiplication circuits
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

def pull (hp : B.Local A p) :
    ∀ {s I} {q : Direction η s I}, Circuit K b A q → Circuit K b B q
  | _,_,_,.leaf x tx => .leaf (fun j => x j ∘ p) (fun j => (tx j).comp hp)
  | _,_,_,.fork x y z tz m =>
      .fork (pull hp x) (pull hp y) (fun j => z j ∘ p) (fun j => (tz j).comp hp) m

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype b] in
theorem out_pull (hp : B.Local A p) (C : Circuit K b A q) :
    (C.pull hp).out = fun j => C.out j ∘ p := by
  cases C <;> rfl

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype b] in
theorem terminal_pull (hp : B.Local A p) (C : Circuit K b A q) (j : s.Leaf) :
    (C.pull hp).terminal j = fun i => C.terminal j i ∘ p := by
  induction C with
  | leaf => rfl
  | @fork _ _ l r _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases (show l.Leaf ⊕ r.Leaf from j) with j|j
    · exact ih₁ j
    · exact ih₂ j

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite G] in
theorem checks_pull (hp : B.Local A p) (C : Circuit K b A q) (φ : b → 𝓞 K →+ G)
    (h : C.Checks φ) : (C.pull hp).Checks φ := by
  induction C with
  | leaf => trivial
  | fork _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1,ih₂ h.2.1,h.2.2⟩

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem record_pull (hp : B.Local A p) {z : b → X → 𝓞 K} (tz : ∀ i, A.Typed I (z i)) :
    record (fun i => z i ∘ p) (fun i => (tz i).comp hp) =
    (record z tz).pull hp := by
  simp [record,Test.tap,Tap.pull]

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem background_pull (hp : B.Local A p) (C : Circuit K b A q) :
    (C.pull hp).background H = (C.background H).pull hp := by
  induction C with
  | leaf x tx => exact record_pull hp tx
  | fork x y z tz m ix iy =>
    simp only [pull,background,map_add,map_sum,ix,iy]
    rw [record_pull hp tz]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Test.tap, Test.pull_run, Cmd.pull, residual, out_pull]
    rfl

theorem read_record {z : b → X → 𝓞 K} (tz : ∀ i, A.Typed I (z i)) :
    (record z tz).read L = ⊥ := by
  rw [record,Test.read_sum]
  refine eq_bot_iff.mpr (Finset.sup_le fun i _ => ?_)
  rw [Test.read_tap]
  refine Read.le_iff.mpr fun W w h => ?_
  rw [Tap.sees_read]
  refine ⟨h.assigns,World.hasTapMod_of_at (h.assigns.typed (.of_forall fun _ => tz i))
    (h.assigns.zero.map fun _ => z i) (h.assigns.zero.map fun _ => z i) ?_⟩
  simp

end Circuit
end ErdosWoods.Comparison.Orders.Tree
