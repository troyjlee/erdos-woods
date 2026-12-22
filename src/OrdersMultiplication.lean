import OrdersLeading

/-!
# Recursive products in scaled packet tests

A leaf window supplies the first order. A tapped leaf of order zero
is also allowed. On every parent sector the two orders add, whereas the
height needed by a child increases by a bounded factor.
-/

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
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
variable {τ : Gal(K/ℚ)} {n : ℕ} {T R : Test K A} {z z' : X → 𝓞 K}
open Jets
variable {a : Angle} {x y : X → 𝓞 K} {j k : ℕ}

theorem streams_leaf {B : Sector} (hx : A.Typed B x) :
    x ∈ streams (Jet.leaf τ hx D t) (.full B) κ τ D 1 t := by
  change ∀ᶠ v in cofinite, ListensAt _ _ _ _ _ _ _ _ v
  refine Eventually.of_forall fun v u hu hu' Z W z hz => ?_
  intro P b M hm _ _ g hg
  apply World.supplies_full.mpr
  have he : (Jet.leaf τ hx D t).scale u = Jet.leaf τ hx D (u*t) := by
    simp only [Jet.leaf,Test.win,Test.scale_run]
  rw [he] at hz
  exact Jet.leaf_sends hm τ hx D (u*t) 0 (Nat.zero_le _) hg.le W z hz

theorem leaf_request {p : Nat.Primes} (b : Budget p) {q : ℝ} (hq : 0 < q)
    (a : Angle) (D : Band) (ht : 0 ≤ t) :
    (Strip.leaf b hq a D t).Wants q (a.leaf D) t := by
  constructor
  · intro r hr
    have hh := Strip.leaf_le (b:=b) (a:=a) (D:=D) (t:=t) hq r hr
    by_cases he : q*r ∈ a.leaf D
    · simpa only [Band.up_of_mem _ _ _ he,max_eq_right ht] using hh
    rw [Band.up_of_notMem _ _ _ he] at hh
    exact hh.trans ht
  intro r hr he
  apply le_antisymm _ (Strip.nonneg _ _)
  exact (Strip.leaf_le hq r hr).trans_eq (Band.up_of_notMem _ _ _ he)

theorem streams_product (hk : 0 < κ)
    (tx : A.Typed a.left x) (ty : A.Typed a.right y) (tz : A.Typed a.mid z)
    {u l : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : t ≤ (1-a.η)/2*min l u)
    (hx : x ∈ streams T (.full a.left) κ τ (a.leaf D) j l)
    (hy : y ∈ streams R (.full a.right) κ τ (a.leaf D) k u) :
    z ∈ streams (T + R + Jet.bind tx ty tz t) (.full a.mid) κ τ D (j+k) t := by
  change ∀ᶠ v in cofinite, ListensAt _ _ _ _ _ _ _ _ v
  have h : ∀ᶠ v in cofinite, ListensAt T (.full a.left) κ τ (a.leaf D) j l x v := hx
  have h' : ∀ᶠ v in cofinite, ListensAt R (.full a.right) κ τ (a.leaf D) k u y v := hy
  filter_upwards [h,h'] with v fx fy
  intro r hr hr' Z W w hw P b M hm hs depth g hg
  let hq := freq_pos (v:=v) (m:=0) hk
  have ht' := mul_le_mul_of_nonneg_left ht hr.le
  rw [mul_left_comm r, mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ (Strip.ratio_pos a).le,
    le_min_iff] at ht'
  have sx : Jet.Sends M (T.scale r) a.left (0,emb v τ) j (Strip.leaf b hq a D (r*l)) x := by
    intro W w hw
    exact World.supplies_full.mp (fx r hr hr' Z W w hw M hm hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hl)))
  have sy : Jet.Sends M (R.scale r) a.right (0,emb v τ) k (Strip.leaf b hq a D (r*u)) y := by
    intro W w hw
    exact World.supplies_full.mp (fy r hr hr' Z W w hw M hm hs (by omega) _
      (leaf_request b hq a D (mul_nonneg hr.le hu)))
  have hf : Strip.Gate a (Strip.leaf b hq a D (r*l)) ⊥ g := hg.gate (a:=a) (l:=r*l) (u:=0) (by simpa using ht'.1)
    (Strip.lit_leaf hq (mul_nonneg hr.le hl)) Strip.lit_bot
  have hq' : Strip.Gate a ⊥ (Strip.leaf b hq a D (r*u)) g := hg.gate (a:=a) (l:=0) (u:=r*u) (by simpa using ht'.2)
    Strip.lit_bot (Strip.lit_leaf hq (mul_nonneg hr.le hu))
  have hz : (Jet.bind tx ty tz t).scale r = Jet.bind tx ty tz (r*t) := by
    simp only [Jet.bind,Test.tap,Test.scale_run]
  rw [map_add,map_add,hz] at hw
  exact World.supplies_full.mpr ((sx.product (Nat.zero_le _) depth hf hq' tx ty tz sy hg.1) W w hw)

#print axioms streams_leaf
#print axioms streams_product
end ErdosWoods.Comparison.Orders.Discount
