import Three.Window.Projections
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
  law : StrictLaw depth 2 s e Bridge.scale F m (17/16) cuts

namespace Broad

open w357961.w560388.w846893 (v973332 w502878)
open w357961.w560388.w779380 (w478944)

/-- The level-one displacements on S and Y are compulsory. Subtract them
before bounding the two projected degrees of a lattice point. -/
theorem projected_bounds {p : ℕ} {P : w478944} (h : 16*(P.Δ+9) ≤ e*P.N)
    (t : v973332 depth → ℕ) (ht : t ∈ Simplex.lattice p P free 0) :
    ∀ d ∈ cuts, w404436 p (w502878 d.1) t ≤ d.2*e*P.N := by
  let i : v973332 depth := Ambient.snd .s rfl
  let j : v973332 depth := Ambient.snd .y rfl
  let u := w614340 p t
  have hs : P.Δ + 3 ≤ u i := by
    have hi : i ∉ free := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h|h
      · have bad := congrArg (fun b : v973332 depth => b.1.1) h
        change Axis.s = Axis.x 0 at bad
        cases bad
      · have bad := (Finset.mem_filter.mp h).2
        change (1:ℕ) = 0 at bad
        cases bad
    have a := ht.1 i
    rw [ite_eq_right hi,Pi.zero_apply,sub_zero] at a
    exact a
  have hy : P.Δ + 3 ≤ u j := by
    have hj : j ∉ free := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h|h
      · have bad := congrArg (fun b : v973332 depth => b.1.1) h
        change Axis.y = Axis.x 0 at bad
        cases bad
      · have bad := (Finset.mem_filter.mp h).2
        change (1:ℕ) = 0 at bad
        cases bad
    have a := ht.1 j
    rw [ite_eq_right hj,Pi.zero_apply,sub_zero] at a
    exact a
  have total : ∑ k, u k ≤ (16:ℝ)*(17/16*P.Δ-3-3) := by
    have q := ht.2
    rw [coordinate_count] at q
    simpa only [Nat.cast_ofNat,Pi.zero_apply,sub_zero] using q
  have step (T : Finset Axis) (v : v973332 depth) :
      w404436 p (w502878 (T.erase v.1.1)) t + w502878 T v.1.1 * u v ≤
      w404436 p (w502878 T) t := by
    have pos (k : v973332 depth) : 0 ≤ u k := by unfold u w614340; positivity
    have m : (∑ k, (w502878 (T.erase v.1.1) k.1.1 * u k +
        if k = v then w502878 T v.1.1 * u v else 0)) ≤ ∑ k, w502878 T k.1.1 * u k := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases he : k = v
      · subst k; simp [w502878]
      · by_cases eq : k.1.1 = v.1.1
        · simp [he,w502878,eq]; split <;> simp [pos k]
        · simp [he,w502878,eq]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at m
    exact m
  have first : w404436 p (w502878 withoutS) t + u i ≤ ∑ k, u k := by
    have s := step Finset.univ i
    simpa [w404436,w502878,withoutS,i,u,Ambient.snd] using s
  have second : w404436 p (w502878 withoutSY) t + u j ≤ w404436 p (w502878 withoutS) t := by
    have s := step withoutS j
    simpa [w404436,w502878,withoutS,withoutSY,j,u,Ambient.snd] using s
  intro d hd
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> dsimp only <;> linarith only [h,total,first,second,hs,hy]

theorem good (σ : ℝ) (hσ : m ≤ σ) :
    ∃ P, Good depth s e σ surplus P (17/16) cuts := by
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
    have h : 16*(P.Δ+9) ≤ e*P.N := by
      have t := q.2.2.1
      rw [show b = 16 from coordinate_count, Nat.cast_ofNat] at t
      exact t
    exact ⟨tests.1 p Axis depth 2 a e σ S, Simplex.test p Axis depth 2 a e σ S count_small
      free cuts (projected_bounds h) _ (retains hσ S hx)⟩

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
  refine calibrateWith (r:=17/16) (by norm_num) cut_bounds (δ:=1/65536) (by norm_num) (by norm_num) ⟨.s⟩ coordinates hk e_pos (by norm_num [e]) (Nat.cast_nonneg _) vol ?_
    price good
  exact_mod_cast (by decide +kernel : 5 ≤ m)

#print axioms inputs
end Broad
end ErdosWoods.Three.Window
