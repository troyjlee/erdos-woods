import Three.Residue.First
import Three.Residue.Extension
import Three.Residue.Return

/-!
# Two-level arithmetic residue approximation at exponents 41 through 190

This theorem specializes the uniform Project 11 residue construction
to length two. The reference statement in §§9–10 of justin, Hexagon
2612.05329v1, uses the fifth-order accuracy needed for many labels.
For a single angular label the fourth-order tolerance leads to the
scales t^41 and J ≥ t^99, with an additional logarithmic factor in the output height. The extension grid has ⌈t⁵/256⌉+2 points,
so its squared loss from t⁻⁴ approximation is of order t⁻³. The linear exchange estimate in `Shear`
reduces the required starting precision. A joint potential for the
height and all local errors in `Harness` keeps the iteration within
the reduced budget.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

/-- Separate level and height exponents in the two-step approximation. -/
theorem weightedMeasured {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {b C : ℕ} (hb : 41 ≤ b) (hb' : b ≤ 190) (hC : 3*b+14 ≤ C)
    (h : SizesAt (3*b-24) J t) : MeasuredLevel d b C J t := by
  let _ := localScale t
  exact fromWindows d hc hb hb' hC h
    (fun _ w B good => ⟨w.first hc B good, w.extend hc B good⟩)

/-- A single level of width t⁻² needs only t⁻⁴ approximation.
The output exponent 137 is compatible with initial scale t^41. -/
theorem sonataMeasured {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Sonata J t) : MeasuredLevel d 41 137 J t :=
  weightedMeasured d hc le_rfl (by decide) (by decide) (h.lower (by decide))

#print axioms sonataMeasured

/-- The earlier discrepancy estimates follow on projecting the joint output. -/
theorem weightedMaxLog {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {b C : ℕ} (hb : 41 ≤ b) (hb' : b ≤ 190) (hC : 3*b+14 ≤ C)
    (h : SizesAt (3*b-24) J t) : SoloLevel d b C J t := by
  intro Λ hs hd
  obtain ⟨𝒥,H,rows⟩ := weightedMeasured d hc hb hb' hC h Λ hs hd
  exact ⟨𝒥,fun p a b => ⟨(H p a b).1,(H p a b).2.1⟩,rows⟩

theorem sonata {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Sonata J t) : SoloLevel d 41 137 J t :=
  weightedMaxLog d hc le_rfl (by decide) (by decide) (h.lower (by decide))

end ErdosWoods.Three.Residue
