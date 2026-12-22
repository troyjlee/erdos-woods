import OrdersLedger

/-!
# The local boxes for two independent rows

Finite flags have a unimodular basis over the number field, integral
at all places. A denominator piece has two fixed directions, with
the entire order assigned to the first one. Its frame has unit
determinant away from a finite exceptional set.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]

structure Anchor (K : Type) [Field K] [NumberField K] where
  basis : Pairing K
  det : basis.det = 1
  integral : ∀ (v : FinPlace K) i k, v.abv (basis i k) ≤ 1
  shift : ℝ
  pos : 0 ≤ shift

namespace Anchor
variable (U : Anchor K)

def room (D : Band) : Box K :=
  ⟨fun i => U.basis i, ![D.lo * U.shift,-D.hi * U.shift]⟩

theorem unit (v : FinPlace K) (D : Band) : (U.room D).UnitDet v := by
  have h : (U.room D).det = U.basis.det := by rw [Matrix.det_fin_two]; rfl
  rw [Box.UnitDet,h,U.det,map_one]

theorem size (D : Band) : (U.room D).vol = (D.lo-D.hi)*U.shift := by
  simp [room,Box.vol,Fin.sum_univ_two,add_mul,sub_eq_add_neg]

theorem refine_at {x : Row K} {D' : Band} (h : D' ≤ D)
    (hx : (U.room D).Contains v x) : (U.room D').Contains v x := by
  obtain ⟨a,small,hx⟩ := hx
  refine ⟨a,fun i => (small i).trans (exp_le_exp.mpr ?_),hx⟩
  fin_cases i
  · exact mul_le_mul_of_nonneg_right (Band.le_iff.mp h).1 U.pos
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp h).2) U.pos

theorem bound {x : Row K} (hx : (U.room D).Contains v x) (k : Fin 2) :
    v.abv (x k) ≤ exp (D.lo*U.shift) := by
  obtain ⟨a,h,rfl⟩ := hx
  rw [Fin.sum_univ_two,Pi.add_apply]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
  · exact (map_mul v.abv (a 0) (U.basis 0 k)).le.trans
      ((mul_le_of_le_one_right (v.abv.nonneg _) (U.integral v 0 k)).trans (h 0))
  · refine (map_mul v.abv (a 1) (U.basis 1 k)).le.trans
      ((mul_le_of_le_one_right (v.abv.nonneg _) (U.integral v 1 k)).trans ((h 1).trans ?_))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) U.pos)

def cross (x : Row K) := U.basis 0 0*x 1 - U.basis 0 1*x 0

theorem cross_bound {x : Row K} (hx : (U.room D).Contains v x) :
    v.abv (U.cross x) ≤ exp (-D.hi * U.shift) := by
  obtain ⟨a,h,rfl⟩ := hx
  have hd := U.det
  rw [Matrix.det_fin_two] at hd
  refine le_trans (le_of_eq ?_) (h 1)
  congr 1
  simp [cross,room,Fin.sum_univ_two]
  linear_combination a 1 * hd

end Anchor

def venue (G : Pairing K) (n : ℕ) (v : FinPlace K) : Box K :=
  ⟨fun i => G i, ![(n:ℝ)*log v.resPrime.val,0]⟩

namespace venue
variable (G : Pairing K) (n : ℕ)

theorem exact (v : FinPlace K) : (venue G n v).Exact v := by
  intro i
  fin_cases i
  · refine ⟨((v.resPrime.val:K)⁻¹)^n,?_⟩
    simp [venue,v.abv_resPrime,exp_nat_mul,exp_log (prime_pos _)]
  · exact ⟨1,by simp [venue]⟩

theorem unit (h : v.abv G.det = 1) : (venue G n v).UnitDet v := by
  rw [Matrix.det_fin_two] at h
  exact h

theorem size (v : FinPlace K) : (venue G n v).vol = n * log v.resPrime.val := by
  simp [venue,Box.vol,Fin.sum_univ_two]

theorem bound (integ : ∀ i k, v.abv (G i k) ≤ 1) {x : Row K}
    (hx : (venue G n v).Contains v x) (k : Fin 2) :
    v.abv (x k) ≤ exp (n * log v.resPrime.val) := by
  obtain ⟨a,h,rfl⟩ := hx
  rw [Fin.sum_univ_two,Pi.add_apply]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
  · exact (map_mul v.abv (a 0) (G 0 k)).le.trans
      ((mul_le_of_le_one_right (v.abv.nonneg _) (integ 0 k)).trans (h 0))
  · refine (map_mul v.abv (a 1) (G 1 k)).le.trans
      ((mul_le_of_le_one_right (v.abv.nonneg _) (integ 1 k)).trans ((h 1).trans ?_))
    exact exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le)

end venue
#print axioms Anchor.cross_bound
#print axioms venue.bound
end ErdosWoods.Comparison.Orders.Discount
