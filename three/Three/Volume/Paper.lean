import Three.Volume.Chosen
import Three.Volume.Movement
import Three.Volume.First
import Three.Volume.Word
import Three.Volume.Coefficients
import Three.Volume.Mass
import Three.Volume.Tails
import Three.Volume.Retain
import Three.Volume.Upper
import Three.Volume.Lower

/-!
# Local comparison for the three-term rule

The two polynomial tests use independent scales 1/1024 and e/32.
The remaining assumption in `paper` is the arithmetic prime and
length comparison at the stated scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961
open Ambient Threshold

namespace Two

theorem tests : Upper ∧ Lower := by
  have fixed := move bounds
  have one := first_lift bounds w227058 w923424 w837317 fixed
  have lifted := word bounds w923424 fixed one
  exact ⟨upper bounds w227058 w923424 fixed one lifted w221840,
    lower bounds w227058 w923424 fixed w295783 one lifted
      (coefficients bounds fixed)⟩

end Two

namespace Paper
open Two

theorem good (σ : ℝ) (hσ : m ≤ σ) :
    ∃ P, Good depth s e σ (quarter depth 2 4 e) P := by
  let b := Fintype.card (G.w036615 depth)
  let P := parameters b 2 4 e σ
  have hs := admissible σ hσ
  have q := bounds b 2 4 e σ P hs.geometryOnly rfl
  refine ⟨P,?_,?_,?_,?_,q.2.2.2.2.2.2.2,?_⟩
  · norm_num [P,parameters,s]
  · rw [width]
    norm_num [P,parameters,b,coordinate_count,lengthScale]
  · norm_num [P,parameters,s,b,coordinate_count,radius,lengthScale]
    ring
  · exact add_nonneg (sq_nonneg _) (le_trans (by positivity) q.1)
  · intro p _ hp Ω Y _ π E hd Z
    let S : Two.Chart p depth 2 4 e σ := ⟨coordinates,hs.geometryOnly,hp,Ω,Y,E,⟨π,hd⟩,Z⟩
    have kept := retain bounds (gaussian bounds) (tails bounds w923424)
      p Axis depth 2 4 e σ S hs.tail.2
    exact ⟨tests.1 p Axis depth 2 4 e σ S, fun z T x K ht hx _ => tests.2 p Axis depth 2 4 e σ S _ kept z T x K ht (by linarith only [hx])⟩

theorem inputs : Inputs s F m :=
  box_inputs gaussian_cost (by decide +kernel : 0 < D) rfl mass.le N_lower m_lower good

theorem nonneg : 0 ≤ F := inputs.nonneg
theorem km : Bridge.scale+1 ≤ m := inputs.km
theorem low : (Bridge.scale:ℝ) ≤ (1-e)*(s.base.N*m) := inputs.low
theorem high : F*Bridge.scale ≤ (1-e)*m := inputs.high
theorem law : Law depth 2 s e Bridge.scale F m := inputs.law

end Paper

open Paper in
theorem paper {J₀ Q : ℕ}
    (cmp : ∀ J : ℝ, J₀ ≤ J → Comparison (w405816 e Rule.table)
      (fun x => (1-e)*Rule.start x-e) s m Q J) :
    Rule.Arithmetic J₀ Q :=
  transfer (T:=Rule.table) (start:=Rule.start) (s:=s) (k:=Bridge.scale) rfl
    (by decide +kernel) e_pos.le e_small nonneg N_upper km low high law cmp

end ErdosWoods.Three.Volume
