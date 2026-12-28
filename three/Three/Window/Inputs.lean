import Three.Window.Recovery
import Three.Volume.Paper

/-!
# The complete local estimate for the simplex

Only the normalizing factor, not its product with the interpolation
capacity, is passed to the arithmetic error estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Window
open w439130 w439130.w873140 w357961
open Ambient Volume Volume.Two

structure Inputs (s : Scale) (F : ℝ) (m : ℕ) : Prop where
  nonneg : 0 ≤ F
  km : Bridge.scale+1 ≤ m
  low : (Bridge.scale:ℝ) ≤ (1-e)*(s.base.N*m)
  law : StrictLaw depth 2 s e Bridge.scale F m (17/16)

namespace Broad

theorem good (σ : ℝ) (hσ : m ≤ σ) :
    ∃ P, Good depth s e σ surplus P (17/16) := by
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
  · intro p _ hp Ω Y hx π E hd Z
    let S : Chart p depth 2 a e σ apertures := ⟨coordinates,hs,hp,Ω,Y,E,⟨π,hd⟩,Z⟩
    have count_small : (Fintype.card (G.w036615 depth) : ℝ) ≤ 16 := by rw [coordinate_count]; norm_num
    exact ⟨tests.1 p Axis depth 2 a e σ S, Simplex.test p Axis depth 2 a e σ S count_small _ (retains hσ S hx)⟩

theorem inputs : Inputs s F m := by
  have hk : 0 < Bridge.scale := by decide +kernel
  have hn : 16*Bridge.scale+1 ≤ m := by decide +kernel
  have h : (16:ℝ)*Bridge.scale ≤ (m:ℝ) := by
    exact_mod_cast (show 16*Bridge.scale ≤ m by omega)
  have vol : 1 + 1/65536 ≤ F*surplus := by
    have half : (factor 60 D:ℝ) = 2*F := by
      unfold F
      exact_mod_cast (show factor 60 D = 2*factor 59 D by decide +kernel)
    have v := factor_pays gaussian_cost (by decide +kernel : 0 < D) rfl
    rw [half] at v
    have hf : 0 ≤ F := Nat.cast_nonneg _
    linarith only [v,mul_le_mul_of_nonneg_left reserved_mass hf]
  have price : F*(Bridge.scale+1)*5*Fintype.card (G.w036615 depth) ≤ (1/65536)*(m:ℝ) := by
    have hF : (factor 75 D:ℝ) = 65536*F := by
      unfold F
      exact_mod_cast (show factor 75 D = 65536*factor 59 D by decide +kernel)
    have hb := Volume.price 75 D
    rw [hF] at hb
    unfold m
    linarith only [hb]
  refine ⟨Nat.cast_nonneg _,by omega,?_,?_⟩
  · rw [width,e]
    linarith only [h,Nat.cast_nonneg (α:=ℝ) Bridge.scale]
  refine calibrateWith (r:=17/16) (by norm_num) (δ:=1/65536) (by norm_num) (by norm_num) ⟨.s⟩ coordinates hk e_pos (by norm_num [e]) (Nat.cast_nonneg _) vol ?_
    price good
  exact_mod_cast (by decide +kernel : 5 ≤ m)

#print axioms inputs
end Broad
end ErdosWoods.Three.Window
