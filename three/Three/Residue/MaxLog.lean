import Three.Residue.First
import Three.Residue.Extension
import Three.Residue.Return

/-!
# Two-level arithmetic residue approximation at exponents 110 through 190

This theorem specializes the uniform Project 11 residue construction
to length two. The reference statement in §§9–10 of justin, Hexagon
2612.05329v1, has C = 1141. We preserve the good prime sets and the
representation, and obtain the stronger bound C ≥ 536 from `SizesAt`
by tracking the true length of each interpolation and using separate
bounds for the two levels. The linear exchange estimate in `Shear`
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
theorem maxLogLevel {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {b C : ℕ} (hb : 110 ≤ b) (hb' : b ≤ 190) (hC : 4*b+96 ≤ C)
    (h : SizesAt C J t) : ResultLevel d b C J t := by
  let _ := localScale t
  exact fromWindows d hc hb hb' hC h
    (fun _ w B good => ⟨w.first hc B good, w.extend hc B good⟩)

/-- Height exponent 536 with level exponent 110. -/
theorem balanced {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Balanced J t) : ResultLevel d 110 536 J t :=
  maxLogLevel d hc le_rfl (by decide) le_rfl h

/-- Height exponent 736 with level exponent 160. -/
theorem swift {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Swift J t) : ResultLevel d 160 736 J t :=
  maxLogLevel d hc (by decide) (by decide) le_rfl h

/-- The two-step approximation with any height exponent at least 856. -/
theorem maxLogAt {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} {C : ℕ} (hC : 856 ≤ C) (h : SizesAt C J t) : ResultAt d C J t :=
  maxLogLevel d hc (by decide) le_rfl hC h

/-- Height exponent 856 with level exponent 190. -/
theorem brief {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Brief J t) : ResultAt d 856 J t :=
  maxLogAt d hc le_rfl h

/-- Height exponent 971 with level exponent 190. -/
theorem compact {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Compact J t) : ResultAt d 971 J t :=
  maxLogAt d hc (by decide : 856 ≤ 971) h

/-- The statement at the original scale. -/
theorem maxLog {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Sizes J t) : Result d J t :=
  maxLogAt d hc (by decide : 856 ≤ 1141) h.toAt

#print axioms balanced
#print axioms swift
#print axioms brief
#print axioms compact
#print axioms maxLog

end ErdosWoods.Three.Residue
