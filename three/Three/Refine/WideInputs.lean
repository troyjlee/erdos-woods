import Three.Refine.WideCharges
import Three.Volume.Paper

/-!
# The local law with the wider aperture

The common comparison gives the same upper test. For the lower
test, substitute the cost for ordered shifts instead of the
uniform charge for all twenty-two coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Refine.Wide
open w439130 w439130.w873140 w357961
open Ambient Threshold Volume Volume.Two

theorem good (σ : ℝ) (hσ : m ≤ σ) :
    ∃ P, Good depth s e σ credit P := by
  let b := Fintype.card (G.w036615 depth)
  let P := parameters b 2 a e σ apertures
  have hs := admissible σ hσ
  have q := bounds b 2 a e σ P hs rfl
  refine ⟨P,?_,?_,?_,?_,q.2.2.2.2.2.2.2,?_⟩
  · norm_num [P,parameters,s]
  · rw [width]
    norm_num [P,parameters,apertures]
  · norm_num [P,parameters,s,apertures,radius,W]
    ring
  · exact add_nonneg (sq_nonneg _) (le_trans (by positivity) q.1)
  · intro p _ hp Ω Y π E hd Z
    let S : Chart p depth 2 a e σ apertures := ⟨coordinates,hs,hp,Ω,Y,E,⟨π,hd⟩,Z⟩
    exact ⟨tests.1 p Axis depth 2 a e σ S, tests.2 p Axis depth 2 a e σ S _ (retains hσ S)⟩

theorem inputs : Inputs s F m :=
  box_inputs gaussian_cost (by decide +kernel : 0 < D) rfl mass N_lower m_lower good

theorem nonneg : 0 ≤ F := inputs.nonneg
theorem km : Bridge.scale+1 ≤ m := inputs.km
theorem low : (Bridge.scale:ℝ) ≤ (1-e)*(s.base.N*m) := inputs.low
theorem high : F*Bridge.scale ≤ (1-e)*m := inputs.high
theorem law : Law depth 2 s e Bridge.scale F m := inputs.law

theorem arithmetic {J₀ Q : ℕ}
    (cmp : ∀ J : ℝ, J₀ ≤ J → Comparison (w405816 e Rule.table)
      (fun x => (1-e)*Rule.start x-e) s m Q J) :
    Rule.Arithmetic J₀ Q :=
  transfer (T:=Rule.table) (start:=Rule.start) (s:=s) (k:=Bridge.scale) rfl
    (by decide +kernel) e_pos.le e_small nonneg N_upper km low high law cmp

end ErdosWoods.Three.Refine.Wide
