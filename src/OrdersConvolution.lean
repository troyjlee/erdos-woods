import OrdersDeliverProducts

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

theorem delivery_convolution {J : Type} [Fintype J] (hk : 0 < κ)
    {left right : J → X → 𝓞 K}
    (tz : A.Typed a.mid z)
    {u l : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : t ≤ (1-a.η)/2*min l u)
    (hx : ∀ i, left i ∈ deliveries T a.left κ τ (a.leaf D) j l)
    (hy : ∀ i, right i ∈ deliveries T a.right κ τ (a.leaf D) k u)
    (hz : Tapped T (output a) κ t (fun x => z x - ∑ i, left i x * right i x)) :
    z ∈ deliveries T a.mid κ τ D (j+k) t := by
  intro v r hr hr' Z W w hw P b M hm m hs depth g hg
  let hq := freq_pos (v:=v) (m:=m) hk
  have ht' := mul_le_mul_of_nonneg_left ht hr.le
  rw [mul_left_comm r, mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ (Strip.ratio_pos a).le,
    le_min_iff] at ht'
  have hf : Strip.Gate a (Strip.leaf b hq a D (r*l)) ⊥ g := hg.gate (a:=a) (l:=r*l) (u:=0)
    (by simpa using ht'.1) (Strip.lit_leaf hq (mul_nonneg hr.le hl)) Strip.lit_bot
  have hq' : Strip.Gate a ⊥ (Strip.leaf b hq a D (r*u)) g := hg.gate (a:=a) (l:=0) (u:=r*u)
    (by simpa using ht'.2) Strip.lit_bot (Strip.lit_leaf hq (mul_nonneg hr.le hu))
  let U : J → W.Val (fun _ => 𝓞 K) := fun j i ω => left j (w i ω) * right j (w i ω)
  apply World.supplies_full.mpr
  refine Jet.restore (T:=M) (W:=W) (c:=output a) (B:=M.jet a.mid (m,emb v τ) (j+k) g)
    (U:=∑ j, U j) (U':=fun i ω => z (w i ω)) (M.ceil_jet _ _ _ hg.1)
    ?_ (hw.assigns.typed (.of_forall fun _ => tz)) ?_
  · rw [map_sum]
    apply World.has_sum
    intro i _
    have a₁ : deliversOn T a.left κ τ (a.leaf D) j l (left i) := hx i
    have a₂ : deliversOn T a.right κ τ (a.leaf D) k u (right i) := hy i
    have s₁ := World.supplies_full.mp (a₁ v r hr hr' Z W w hw M hm m hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hl)))
    have s₂ := World.supplies_full.mp (a₂ v r hr hr' Z W w hw M hm m hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hu)))
    have hp := Jet.gate M hs depth hf hq' s₁ s₂
    rw [← map_mul] at hp
    exact hp
  · convert hz v r hr hr' Z W w hw using 1
    funext i ω
    simp [Pi.sub_apply,Finset.sum_apply,U]

#print axioms delivery_convolution
end ErdosWoods.Comparison.Orders.Discount
