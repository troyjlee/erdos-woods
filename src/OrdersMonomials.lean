import OrdersLedger

/-!
# Archimedean and nonarchimedean bounds for symmetric products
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
open Finset
namespace Power
variable {n : ℕ} {M : Pairing K}

theorem arch_binomial {a j : ℕ} (w : InfinitePlace K) {x y : K} {z : ℝ}
    (hx : w x ≤ z) (hy : w y ≤ z) :
    w (binomial x y a j) ≤ binomial z z a j := by
  rw [binomial,binomial,map_mul,map_mul,map_pow,map_pow,w.map_natCast]
  have x0 := (Place.inf w).abv.nonneg x
  have y0 := (Place.inf w).abv.nonneg y
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ x0 hx _)
    (pow_le_pow_left₀ y0 hy _) (pow_nonneg y0 _) (pow_nonneg (x0.trans hx) _))
    (Nat.cast_nonneg _)

theorem arch (w : InfinitePlace K) {b : ℝ}
    (h : ∀ i j, w (M i j) ≤ exp b) (i k : Rows n) :
    w (rho n M i k) ≤ exp ((n:ℝ)*log 2 + n*b) := by
  let B : Pairing ℝ := fun _ _ => exp b
  have all (l : Rows n) : w (rho n M i l) ≤ rho n B i l := by
    unfold rho
    refine ((Place.inf w).abv.sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    refine ((Place.inf w).abv.sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    change w _ ≤ _
    split
    · rw [map_mul]
      have h₁ := arch_binomial (a:=i.val) (j:=j) w (h 0 0) (h 0 1)
      have h₂ := arch_binomial (a:=n-i.val) (j:=r) w (h 1 0) (h 1 1)
      exact mul_le_mul h₁ h₂ ((Place.inf w).abv.nonneg _)
        (((Place.inf w).abv.nonneg _).trans h₁)
    exact (map_zero _).le
  have hs := eval_row n B i 1 1
  simp only [B,one_pow,mul_one,←two_mul] at hs
  refine (all k).trans ((single_le_sum (f:=fun l => rho n B i l)
    (fun l _ => ((Place.inf w).abv.nonneg _).trans (all l)) (mem_univ k)).trans ?_)
  rw [hs,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),mul_pow,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_nat_mul]

theorem local_binomial {x y : K} {z w : ℝ} {a j : ℕ} (_hj : j ≤ a)
    (hx : v.abv x ≤ exp z) (hy : v.abv y ≤ exp w) :
    v.abv (binomial x y a j) ≤ exp (j*z+(a-j:ℕ)*w) := by
  rw [binomial,map_mul,map_mul,map_pow,map_pow,exp_add,exp_nat_mul,exp_nat_mul]
  have hc : v.abv (a.choose j) ≤ 1 := by simpa using v.abv_le_one (a.choose j)
  refine (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (v.abv.nonneg _) _)
    (pow_nonneg (v.abv.nonneg _) _)) hc).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (v.abv.nonneg _) hx _)
    (pow_le_pow_left₀ (v.abv.nonneg _) hy _) (by positivity) (by positivity)

theorem finite (v : FinPlace K) {z w : ℝ}
    (h : ∀ i, v.abv (M i 0) ≤ exp z) (h' : ∀ i, v.abv (M i 1) ≤ exp w)
    (i k : Rows n) :
    v.abv (rho n M i k) ≤ exp (k.val*z+(n-k.val:ℕ)*w) := by
  unfold rho
  refine (v.isNonarchimedean.apply_sum_le_sup
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))).trans (sup'_le _ _ fun j hj => ?_)
  refine (v.isNonarchimedean.apply_sum_le_sup
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))).trans (sup'_le _ _ fun r hr => ?_)
  split
  · rename_i hsum
    rw [map_mul]
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    refine (mul_le_mul (local_binomial hj' (h 0) (h' 0))
      (local_binomial hr' (h 1) (h' 1)) (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [←exp_add,←hsum,show n-(j+r) = i.val-j+(n-i.val-r) from by omega]
    push_cast
    exact le_of_eq (congrArg exp (by ring))
  rw [map_zero]
  exact (exp_pos _).le

end Power
#print axioms Power.arch
#print axioms Power.finite
end ErdosWoods.Comparison.Orders.Discount
