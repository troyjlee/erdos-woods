import Three.Residue.First
import Three.Residue.Extension
import Three.Residue.Return

/-!
# Two-level arithmetic residue approximation at exponent 190

This theorem specializes the uniform Project 11 residue construction
to length two at the powers in §§9–10 of justin, Hexagon 2612.05329v1.
The good prime sets and the conclusion use the unchanged Project 11
representation. The only numerical inputs are `Sizes`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

theorem maxLog {A : v746865} (d : v622112 A) (hc : d.w339979 2000)
    {J t : ℝ} (h : Sizes J t) : Result d J t := by
  let _ := localScale t
  exact fromWindows d hc h (fun _ w B good => ⟨w.first hc B good, w.extend hc B good⟩)

#print axioms maxLog

end ErdosWoods.Three.Residue
