import SpectralSupply

/-!
# Integral steps for the two phases of a scalar sink

Subtract a fixed integral step, stopping at each of the two
intermediate targets. With K steps per phase the choice d = U/K+1
works for every entry of every vector bounded by U.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Stairs
open Finset
variable {h l b U K d j : ℕ}

def stair (a b d j : ℕ) := max b (a-j*d)

theorem start (lo : l ≤ h) : stair h l d 0 = h := by simp [stair,max_eq_right lo]

theorem end_at (bound : h ≤ K*d) : stair h l d K = l := by
  simp [stair, Nat.sub_eq_zero_of_le bound]

theorem range_bound (lo : l ≤ h) : l ≤ stair h l d j ∧ stair h l d j ≤ h :=
  ⟨le_max_left _ _,max_le lo (Nat.sub_le ..)⟩

theorem step : stair h l d (j+1) ≤ stair h l d j ∧ stair h l d j ≤ stair h l d (j+1)+d := by
  unfold stair
  rw [Nat.succ_mul]
  omega

theorem suffice (U : ℕ) (hk : 0 < K) : U ≤ K * (U/K+1) := by
  rw [Nat.mul_succ]
  have := Nat.mod_add_div U K
  have := Nat.mod_lt U hk
  omega

def path (h l b K d j : ℕ) :=
  if j ≤ K then stair h l d j else stair l b d (j-K)

theorem path_start (lo : l ≤ h) : path h l b K d 0 = h := by
  rw [path,ite_eq_left (Nat.zero_le _),start lo]

theorem middle (bound : h ≤ K*d) : path h l b K d K = l := by
  rw [path,ite_eq_left le_rfl,end_at bound]

theorem finish (hk : 0 < K) (lo : l ≤ h) (bound : h ≤ K*d) : path h l b K d (2*K) = b := by
  rw [path,ite_eq_right (by omega : ¬2*K ≤ K),show 2*K-K=K by omega,end_at (lo.trans bound)]

theorem limits (lo : l ≤ h) (bl : b ≤ l) : b ≤ path h l b K d j ∧ path h l b K d j ≤ h := by
  unfold path
  split
  · exact ⟨bl.trans (range_bound lo).1,(range_bound lo).2⟩
  · exact ⟨(range_bound bl).1,(range_bound bl).2.trans lo⟩

theorem lower_phase (hj : K ≤ j) (bl : b ≤ l) (bound : h ≤ K*d) :
    path h l b K d j = stair l b d (j-K) := by
  rcases hj.eq_or_lt with rfl|hlt
  · rw [middle bound,Nat.sub_self,start bl]
  · exact ite_eq_right hlt.not_ge

theorem change (bl : b ≤ l) (bound : h ≤ K*d) :
    path h l b K d (j+1) ≤ path h l b K d j ∧
    path h l b K d j ≤ path h l b K d (j+1) + d := by
  rcases lt_or_ge j K with hj|hj
  · unfold path
    rw [ite_eq_left (Nat.succ_le_of_lt hj),ite_eq_left hj.le]
    exact step
  · rw [lower_phase (by omega : K ≤ j+1) bl bound,lower_phase hj bl bound,
      show j+1-K=j-K+1 by omega]
    exact step

#print axioms change
end ErdosWoods.Comparison.Orders.Filtration.Stairs
