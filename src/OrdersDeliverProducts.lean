import OrdersDelivery

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open Jets
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {τ : Gal(K/ℚ)} {n : ℕ} {T R : Test K A} {x y z : X → 𝓞 K} {I : Sector}
variable {a : Angle} {j k : ℕ}

theorem delivery_leaf (hx : A.Typed I x) :
    x ∈ deliveries (Jet.leaf τ hx D t) I κ τ D 1 t := by
  intro v u hu hu' Z W z hz P b M hm m hs _ g hg
  apply World.supplies_full.mpr
  have he : (Jet.leaf τ hx D t).scale u = Jet.leaf τ hx D (u*t) := by
    simp only [Jet.leaf,Test.win,Test.scale_run]
  rw [he] at hz
  exact Jet.leaf_sends hm τ hx D (u*t) m hs hg.le W z hz

theorem delivery_product (hk : 0 < κ)
    (tx : A.Typed a.left x) (ty : A.Typed a.right y) (tz : A.Typed a.mid z)
    {u l : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : t ≤ (1-a.η)/2*min l u)
    (hx : x ∈ deliveries T a.left κ τ (a.leaf D) j l)
    (hy : y ∈ deliveries R a.right κ τ (a.leaf D) k u) :
    z ∈ deliveries (T + R + Jet.bind tx ty tz t) a.mid κ τ D (j+k) t := by
  change deliversOn T a.left κ τ (a.leaf D) j l x at hx
  change deliversOn R a.right κ τ (a.leaf D) k u y at hy
  intro v r hr hr' Z W w hw P b M hm m hs depth g hg
  let hq := freq_pos (v:=v) (m:=m) hk
  have ht' := mul_le_mul_of_nonneg_left ht hr.le
  rw [mul_left_comm r, mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ (Strip.ratio_pos a).le,
    le_min_iff] at ht'
  have sx : Jet.Sends M (T.scale r) a.left (m,emb v τ) j (Strip.leaf b hq a D (r*l)) x := by
    intro W w hw
    exact World.supplies_full.mp (hx v r hr hr' Z W w hw M hm m hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hl)))
  have sy : Jet.Sends M (R.scale r) a.right (m,emb v τ) k (Strip.leaf b hq a D (r*u)) y := by
    intro W w hw
    exact World.supplies_full.mp (hy v r hr hr' Z W w hw M hm m hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hu)))
  have hf : Strip.Gate a (Strip.leaf b hq a D (r*l)) ⊥ g := hg.gate (a:=a) (l:=r*l) (u:=0) (by simpa using ht'.1)
    (Strip.lit_leaf hq (mul_nonneg hr.le hl)) Strip.lit_bot
  have hq' : Strip.Gate a ⊥ (Strip.leaf b hq a D (r*u)) g := hg.gate (a:=a) (l:=0) (u:=r*u) (by simpa using ht'.2)
    Strip.lit_bot (Strip.lit_leaf hq (mul_nonneg hr.le hu))
  have hz : (Jet.bind tx ty tz t).scale r = Jet.bind tx ty tz (r*t) := by
    simp only [Jet.bind,Test.tap,Test.scale_run]
  rw [map_add,map_add,hz] at hw
  exact World.supplies_full.mpr ((sx.product hs depth hf hq' tx ty tz sy hg.1) W w hw)

#print axioms delivery_leaf
#print axioms delivery_product
end ErdosWoods.Comparison.Orders.Discount
