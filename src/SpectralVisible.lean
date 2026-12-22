import SpectralJetInterp

/-!
# Literal and residue signals supplied by a reading form a submodule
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

def visible (D : Type) [CommRing D] (U : Reading L E) (t : ℝ) : Submodule D (X → D) where
  carrier := {r | see L E t r ≤ U}
  zero_mem' := by
    refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
    exact World.at_zero
  add_mem' := by
    intro a b ha hb
    refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
    exact (World.sees_tap.mp (hx.mono ha)).2.add (World.sees_tap.mp (hx.mono hb)).2
  smul_mem' := by
    intro c a ha
    refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
    exact (World.sees_tap.mp (hx.mono ha)).2.map (fun _ y => c*y)

theorem mem_visible {r : X → D} :
    r ∈ visible D U t ↔ see L E t r ≤ U := Iff.rfl

theorem visible_anti (hth : t ≤ h) : visible D U h ≤ visible D U t := by
  intro r hr
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp (hx.mono hr)).2.cool (by simpa using hth)

theorem visible_mono {V : Reading L E} (hUV : U ≤ V) : visible D U t ≤ visible D V t :=
  fun _ hr => le_trans (mem_visible.mp hr) hUV

theorem visible_map {B : Type} [CommRing B] (f : D → B) {r : X → D}
    (hr : r ∈ visible D U t) : f ∘ r ∈ visible B U t := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp (hx.mono hr)).2.map (fun _ => f)

theorem visible_divide [IsDomain D] {c : D} (hc : c ≠ 0) {r : X → D}
    (hr : c • r ∈ visible D U t) : r ∈ visible D U t := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp (hx.mono hr)).2.of_factors
    (.of_forall fun _ _ _ => mul_left_cancel₀ hc)

#print axioms visible_divide

end ErdosWoods.Comparison.Orders.Tree.Polar
