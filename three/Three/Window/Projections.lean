import Three.Window.Units

/-!
# The prices of the two projected degrees

The three prices are increasing. The weighted degree is a positive
combination of the total degree, the degree away from S and the degree
away from both S and Y. Each projection saves one more width.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Three.Window
open Ambient w357961.w560388.w846893

def withoutS : Finset Axis := Finset.univ.erase .s
def withoutSY : Finset Axis := withoutS.erase .y
def cuts : List (Finset Axis × ℝ) := [(withoutS,1), (withoutSY,15/16)]

theorem cut_bounds : ∀ d ∈ cuts, d.2 ≤ 2 := by
  intro d hd
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> norm_num

variable {p : ℕ}

theorem price_split (m : v174850 depth) :
    v957260 p rowPrice m =
      (394736/30100000)*v957260 p 1 m +
      (42*394736/30100000)*v957260 p (w502878 withoutS) m +
      (1-43*394736/30100000)*v957260 p (w502878 withoutSY) m := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : i.1.1 <;> simp [rowPrice,unit,w502878,withoutSY,withoutS] <;> ring

theorem projected_cost [Fact p.Prime] {K : Type} [Field K] {G : RingAt K} {e L : ℝ}
    (he : 0 < e) (hl : 0 < L)
    (h : G ∈ w240864 p depth K 1 (10626/10000*e*L))
    (hc : ∀ d ∈ cuts, G ∈ w240864 p depth K (w502878 d.1) ((d.2+1/10000)*e*L)) :
    G ∈ w240864 p depth K rowPrice (973664/1000000*e*L) := by
  refine w516864.2 fun m hm => ?_
  have ha := w516864.1 h m hm
  have hb := w516864.1 (hc (withoutS,1) (by simp [cuts])) m hm
  have hd := w516864.1 (hc (withoutSY,15/16) (by simp [cuts])) m hm
  rw [price_split]
  dsimp only at hb hd
  linarith only [ha,hb,hd,mul_pos he hl]

end ErdosWoods.Three.Window
