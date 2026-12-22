import SelectedCascadeBlock

/-!
# Partial fractions at the right endpoints of separated intervals

Insertion of one endpoint pair gives the residue formula by induction.
The proof is algebraic and works also on the reflected list.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

structure Intervals (D : Type) [LinearOrder D] where
  a : D → ℝ
  b : D → ℝ
  pos : ∀ i, a i < b i
  apart : ∀ {i j}, i < j → b i < a j

namespace Intervals
variable (J : Intervals D) {i j : D} {s : Finset D}

def reflect : Intervals Dᵒᵈ where
  a i := -J.b i
  b i := -J.a i
  pos i := neg_lt_neg (J.pos i)
  apart := fun {_ _} h => neg_lt_neg (J.apart h)

def mass (i : D) := J.b i - J.a i

theorem positive (i : D) : 0 < J.mass i := sub_pos.mpr (J.pos i)

theorem increasing : StrictMono J.b :=
  fun _ _ h => (J.apart h).trans (J.pos _)

theorem distinct (i j : D) : J.b i ≠ J.a j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact (J.apart h).ne
  · exact (J.pos i).ne'
  · exact ((J.pos j).trans (J.increasing h)).ne'

def ratio (x : ℝ) (i : D) := (x - J.a i) / (x - J.b i)

def residue (s : Finset D) (i : D) :=
  J.mass i * ∏ j ∈ s.erase i, J.ratio (J.b i) j

theorem ratio_pos (h : i ≠ j) : 0 < J.ratio (J.b i) j := by
  unfold ratio
  rcases h.lt_or_gt with h|h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (J.apart h)) (sub_neg.mpr (J.increasing h))
  · exact div_pos (sub_pos.mpr ((J.pos j).trans (J.increasing h))) (sub_pos.mpr (J.increasing h))

theorem res_pos (s : Finset D) (i : D) : 0 < J.residue s i :=
  mul_pos (J.positive i) (prod_pos fun _ h => J.ratio_pos (ne_of_mem_erase h).symm)

theorem insert_self (hs : i ∉ s) :
    J.residue (insert i s) i = J.mass i * ∏ j ∈ s, J.ratio (J.b i) j := by
  rw [residue,erase_insert hs]

theorem insert_other (h : j ≠ i) (hs : j ∉ s) :
    J.residue (insert j s) i = J.residue s i * J.ratio (J.b i) j := by
  rw [residue,erase_insert_of_ne h,prod_insert (fun hj => hs (mem_of_mem_erase hj)),residue]
  ring

private theorem step {x : ℝ} (hi : x ≠ J.b i) (hj : x ≠ J.b j) (h : j ≠ i) (u : ℝ) :
    J.ratio x j * (u / (x-J.b i)) =
    J.mass j / (x-J.b j) * (u / (J.b j-J.b i)) +
      u * J.ratio (J.b i) j / (x-J.b i) := by
  have hd := J.increasing.injective.ne h
  unfold ratio mass
  rw [show J.b i-J.b j = -(J.b j-J.b i) by ring]
  have := sub_ne_zero.mpr hd
  field_simp
  ring

theorem partial_fractions (s : Finset D) (x : ℝ) (hx : ∀ i ∈ s, x ≠ J.b i) :
    ∏ i ∈ s, J.ratio x i = 1 + ∑ i ∈ s, J.residue s i / (x-J.b i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j s hj ih =>
    have hjx := hx j (mem_insert_self ..)
    have hb : ∀ i ∈ s, J.b j ≠ J.b i :=
      fun i hi => J.increasing.injective.ne (ne_of_mem_of_not_mem hi hj).symm
    have hc : ∀ i ∈ s, x ≠ J.b i := fun i hi => hx i (mem_insert_of_mem hi)
    have e : J.ratio x j = 1 + J.mass j / (x-J.b j) := by
      unfold ratio mass
      field_simp
      ring
    rw [prod_insert hj,sum_insert hj,ih x hc,J.insert_self hj,ih (J.b j) hb,
      mul_add, mul_one,mul_sum]
    have hh := sum_congr (s₁:=s) rfl fun i hi =>
      J.step (hc i hi) hjx (ne_of_mem_of_not_mem hi hj).symm (J.residue s i)
    simp only [sum_add_distrib,←mul_sum] at hh
    have h' : ∑ i ∈ s, J.residue (insert j s) i / (x-J.b i) =
        ∑ i ∈ s, J.residue s i * J.ratio (J.b i) j / (x-J.b i) := by
      exact sum_congr rfl fun i hi => by rw [J.insert_other (ne_of_mem_of_not_mem hi hj).symm hj]
    rw [h',←mul_sum,hh,e]
    ring

#print axioms partial_fractions
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
