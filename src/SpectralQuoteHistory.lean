import OrdersSweepSelection

/-!
# Combining background and selected-level savings at disjoint slots
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}

variable {A C : Type} [Fintype A] [Fintype C]
namespace Bands
variable {B : Bands v.resPrime A} {V : C → Type}
variable [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]
variable {red : ∀ i, 𝓞 K →+ V i}
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}


variable {Q : Quote A Gal(K/ℚ) C j t h} {n : A → Gal(K/ℚ) → ℕ}

def Vacant (Q : Quote A Gal(K/ℚ) C j t h) (n : A → Gal(K/ℚ) → ℕ) : Prop :=
  ∀ a l, 0 < n a l → ∀ i, Q.main a l i = 0

omit [Fintype A] [Fintype C] in
def addOrders (Q : Quote A Gal(K/ℚ) C j t h) (n : A → Gal(K/ℚ) → ℕ) (ht : t ≤ h) :
    Quote A Gal(K/ℚ) C j t h where
  main a l i := if i.val < n a l then h-t else Q.main a l i
  aux := Q.aux
  main_range a l i := by
    split
    · exact ⟨sub_nonneg.mpr ht,le_rfl⟩
    · exact Q.main_range a l i
  aux_range := Q.aux_range

omit [Fintype A] [Fintype C] [∀ i, Finite (V i)] in
theorem Supply.add_orders {ht : t ≤ h} (hs : B.Supply T I red Q U r)
    (ho : B.Supply T I red (Quote.orders C j n ht) U r) :
    B.Supply T I red (addOrders Q n ht) U r := by
  refine ⟨?_,hs.aux⟩
  intro a l i hi
  by_cases hp : i.val < n a l
  · have he : 0 < (Quote.orders C j n ht).main a l i := by
      simpa only [addOrders,Quote.orders,ite_eq_left hp] using hi
    simpa only [rates,addOrders,Quote.orders,ite_eq_left hp] using ho.main a l i he
  · have he : 0 < Q.main a l i := by simpa only [addOrders,ite_eq_right hp] using hi
    simpa only [rates,addOrders,ite_eq_right hp] using hs.main a l i he

omit [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)] in
theorem discount_addOrders (B : Bands v.resPrime A) (V : C → Type)
    (ht : t ≤ h) (hc : Vacant Q n) (hn : ∀ a l, n a l ≤ j) :
    B.discount V (addOrders Q n ht) = B.discount V Q + (h-t)*B.Credit n := by
  rw [←B.order_discount (V:=V) ht hn]
  have hm (a l i) :
      (addOrders Q n ht).main a l i = Q.main a l i + (Quote.orders C j n ht).main a l i := by
    by_cases h₀ : i.val < n a l
    · simp [addOrders,Quote.orders,h₀,hc a l (Nat.zero_le i.val |>.trans_lt h₀) i]
    · simp [addOrders,Quote.orders,h₀]
  simp only [discount,hm,mul_add,sum_add_distrib,residueCredit]
  simp only [addOrders,Quote.orders,zero_mul,sum_const_zero]
  ring

#print axioms Supply.add_orders
#print axioms discount_addOrders

end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
