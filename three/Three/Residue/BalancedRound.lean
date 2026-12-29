import Three.Residue.LinearRound

/-!
# Simultaneous rounding of the degree and local errors

The global degree is nonnegative. We scale it so that the cost of
one projection is at most a small fraction of the available local
potential. This makes it possible to control both the degree and
*every* surviving local error after a long series of projections.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466

variable {A : v746865} (d : v622112 A) {ι : Type} (P : ι → Nat.Primes)
  (y : ∀ i, (A.res (P i)).M.F) (T : Finset ι) (β L : ℝ)

def balance (v : A.M.F) := β * d.D v +
  ∑ i ∈ T, score L (dist (A.w420401 (P i) v) (y i))

theorem balanced_round {u : A.M.F} {R B : ℝ}
    (hu : IsRat d u R B) (hy : ∀ i, (y i).v463997 = 0) (hL : 10 ≤ L) :
    ∃ v, A.w152852 v ∧ w322661 v 1 (R+2) ∧ dist v u ≤ 2 ∧ |v.v463997| ≤ 2 ∧
      β * d.D v + (∑ i ∈ T, score L (dist (A.w420401 (P i) v) (y i) + 1/L)) ≤
        balance d P y T β L u + (∑ i ∈ T, score L (dist (A.w420401 (P i) u) (y i))) * (16/L^2) := by
  let x := fun i => A.w420401 (P i) u
  let w := fun i => weight L (dist (x i) (y i))
  have hx : ∀ i, (x i).v463997 = 0 := fun i => ((w194888 _ _).1.trans hu.mean)
  obtain ⟨v,hv,grid,near,mean,linear_bound⟩ := bill_round d P x y T β w hx hy hu
  refine ⟨v,hv,grid,near,mean,?_⟩
  have hh : ∀ i, dist (A.w420401 (P i) v) (x i) ≤ 2 :=
    fun i => (w586893 _ _ _).trans near
  have aux : (∑ i ∈ T, score L (dist (A.w420401 (P i) v) (y i) + 1/L)) ≤
      ∑ i ∈ T, (score L (dist (x i) (y i)) * (1 + 16/L^2) +
        (w i * linear (x i) (y i) (A.w420401 (P i) v) -
         w i * linear (x i) (y i) (x i))) := by
    exact Finset.sum_le_sum fun i _ => by rw [←mul_sub]; exact score_local hL (hh i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at aux
  unfold balance
  unfold bill at linear_bound
  unfold x at w aux linear_bound
  linarith only [linear_bound,aux]

theorem balance_le {u v : A.M.F} {Z : Finset ι} {y' : ∀ i, (A.res (P i)).M.F}
    {F c N : ℝ} (hβ : 0 ≤ β) (hL : 0 < L) (fu : A.w152852 u)
    (base : balance d P y T β L u ≤ c * N) (hc : c ≤ 8)
    (step : β * d.D v + (∑ i ∈ T, score L (dist (A.w420401 (P i) v) (y i) + 1/L)) ≤
        balance d P y T β L u + (∑ i ∈ T, score L (dist (A.w420401 (P i) u) (y i))) * (16/L^2))
    (ht : Z ⊆ T) {v' : A.M.F}
    (near : ∀ i ∈ Z, dist (A.w420401 (P i) v') (y' i) ≤ dist (A.w420401 (P i) v) (y i) + 1/L)
    (hD : d.D v' ≤ d.D v + F) (hF : β * F ≤ 212 * N / L^2) (hN : 0 ≤ N) :
    balance d P y' Z β L v' ≤ (c + 340/L^2)*N := by
  have small : (∑ i ∈ T, score L (dist (A.w420401 (P i) u) (y i))) ≤ 8 * N := by
    unfold balance at base
    linarith only [base, mul_nonneg hβ (d.w285291 fu),mul_le_mul_of_nonneg_right hc hN]
  have last : (∑ i ∈ Z, score L (dist (A.w420401 (P i) v') (y' i))) ≤
      ∑ i ∈ T, score L (dist (A.w420401 (P i) v) (y i) + 1/L) :=
    (Finset.sum_le_sum fun i hi => score_mono hL dist_nonneg (near i hi)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => (score_pos _ _).le)
  have cap := mul_le_mul_of_nonneg_right small (show (0:ℝ) ≤ 16/L^2 by positivity)
  unfold balance
  simp only [div_eq_mul_inv] at hF cap step last ⊢
  linarith only [base,step,cap,hF,last,mul_le_mul_of_nonneg_left hD hβ]

end ErdosWoods.Three.Residue
