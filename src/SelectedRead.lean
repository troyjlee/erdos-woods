import SelectedOrders

/-!
# Reading the order-one and order-two functions

An order-two request contributes its combined reading G. The two
columns label disjoint sets of slots even when their frequency
intervals overlap, so their sum is exactly the full sum over slots.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral Finset
open scoped Classical

variable {s : Size} {p : Nat.Primes} {b : Bool} {i : ℕ} {u v z : ℝ} {x : Slot}

def read (s : Size) (b : Bool) (z : ℝ) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) :=
  (lookup s b z).elim 0 fun x => if layersAt s x z = 1 then F x z else G z

def readAt (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ)
    (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) :=
  read s b ((p.val:ℝ)^i*u) F G

variable (F : Slot → ℝ → ℝ) (G : ℝ → ℝ)

theorem readAt_active :
    readAt s p b i u F G = (active s p b i u).elim 0 fun x =>
      if multiplicity s p b i u = 1 then F x ((p.val:ℝ)^i*u) else G ((p.val:ℝ)^i*u) := by
  rw [readAt,read,multiplicity_active,active]
  cases lookup s b ((p.val:ℝ)^i*u) <;> rfl

theorem readAt_zero (h : multiplicity s p b i u = 0) :
    readAt s p b i u F G = 0 := by
  rw [readAt_active,multiplicity_zero_iff.mp h]
  rfl

theorem readAt_one (hx : active s p b i u = some x) (h : multiplicity s p b i u = 1) :
    readAt s p b i u F G = F x ((p.val:ℝ)^i*u) := by
  simp [readAt_active,hx,h]

theorem readAt_two (h : multiplicity s p b i u = 2) :
    readAt s p b i u F G = G ((p.val:ℝ)^i*u) := by
  simp [readAt_active,(multiplicity_two_iff.mp h).1,h]

theorem active_one (hx : active s p b i u = some x) (hm : multiplicity s p b i u = 1) :
    s.AtOne x ((p.val:ℝ)^i*u) := by
  obtain ⟨_,_,hz⟩ := active_some.mp hx
  refine ⟨Set.Ico_subset_Icc_self hz,fun he => ?_⟩
  rw [multiplicity_active,hx] at hm
  change layersAt s x _ = 1 at hm
  by_contra! h
  have hc : layersAt s x ((p.val:ℝ)^i*u) = 2 :=
    ite_eq_left ⟨he,h.1.le,h.2⟩
  omega

theorem active_two (hm : multiplicity s p b i u = 2) :
    b = false ∧ active s p b i u = some Size.mainSlot ∧
      (p.val:ℝ)^i*u ∈ Set.Ico (6-(s.width:ℝ)) (6+s.width) := by
  have h := multiplicity_two_iff.mp hm
  refine ⟨?_,h⟩
  have hk := (active_some.mp h.1).2.1
  cases b
  · rfl
  · exact False.elim ((by decide : (1:ℕ) ≠ 5) hk)

def pieceValue (s : Size) (x : Slot) (z : ℝ) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) :=
  if z ∈ Set.Ico (x.a:ℝ) x.b then (if layersAt s x z = 1 then F x z else G z) else 0

theorem read_sum (s : Size) (z : ℝ) :
    (∑ b : Bool, read s b z F G) = (s.slots.map fun x => pieceValue s x z F G).sum := by
  have he (b : Bool) : read s b z F G = ∑ x ∈ s.slots.toFinset,
      if hit s b z x then (if layersAt s x z = 1 then F x z else G z) else 0 := by
    rw [read,← sum_hits,← List.sum_toFinset _ (slots_nodup _)]
  simp_rw [he]
  rw [sum_comm,← List.sum_toFinset _ (slots_nodup s)]
  refine sum_congr rfl fun x hx => ?_
  have h := List.mem_toFinset.mp hx
  rcases Slot.ranges h with ⟨hk,_⟩|⟨hk,_⟩ <;>
    simp [hit,power,h,hk,pieceValue]

end ErdosWoods.Comparison.Orders.Haar
