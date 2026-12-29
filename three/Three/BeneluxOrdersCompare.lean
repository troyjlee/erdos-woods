import Three.BeneluxOrdersLoss

/-!
# Where the first-order size tests can be improved

If the product of reduced denominators has not decreased, an improvement
in the lower form is impossible. The upper form can only improve with
positive even second order, and the second ratio must be near one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

variable {a b m n k : ℕ}

theorem raw_lt (lt : a < b) : raw a b n k < raw (a+1) (b+1) n k := by
  have hb : 0 < b := by omega
  have e : (a:ℝ) < b := by exact_mod_cast lt
  have h : (a:ℝ)/b < ((a:ℝ)+1)/(b+1) := by field_simp; linarith
  unfold raw
  push_cast
  calc
    _ ≤ (a:ℝ)^(k+1) * (((a:ℝ)+1)/(b+1))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le n) (by positivity)
    _ < _ := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)) (by positivity)

theorem first_lt_den (ha : 0 < a) (lt : a < b) :
    (lower_form a b 1 0).natAbs < den a b 1 0 * den (a+1) (b+1) 1 0 := by
  have hb : 0 < b := by omega
  have h : loss a b 1 0 < 1 := by
    unfold loss
    rw [pow_zero]
    linarith only [raw_lt (n:=1) (k:=0) lt]
  have hp : 0 < (den a b 1 0:ℝ) * den (a+1) (b+1) 1 0 :=
    mul_pos (by exact_mod_cast den_pos hb) (by exact_mod_cast den_pos (Nat.succ_pos b))
  have f : -(lower_form a b 1 0:ℝ) < (den a b 1 0:ℝ) * den (a+1) (b+1) 1 0 := by
    rw [lower_eq hb]
    exact mul_lt_of_lt_one_right hp h
  have f' : -lower_form a b 1 0 < (den a b 1 0:ℤ) * den (a+1) (b+1) 1 0 :=
    by exact_mod_cast f
  have g : loss a b 0 0 = 0 := by simp [loss,raw]
  have i : 0 < loss a b 1 0 := g ▸ loss_strict lt (by decide : 0 < 1)
  have q : 0 < -(lower_form a b 1 0:ℝ) := by rw [lower_eq hb];exact mul_pos hp i
  have q' : 0 < -lower_form a b 1 0 := by exact_mod_cast q
  rw [←Int.natCast_mul] at f'
  omega

theorem den_le_lower (ha : 4 ≤ a) (hb : 0 < b) (hk : 0 < k) :
    den a b n k * den (a+1) (b+1) n k ≤ (lower_form a b n k).natAbs := by
  have h : (den a b n k:ℝ) * den (a+1) (b+1) n k ≤ -(lower_form a b n k : ℝ) := by
    rw [lower_eq hb]
    exact le_mul_of_one_le_right (by positivity) (unit_loss ha hb hk)
  have h' : (den a b n k:ℤ) * den (a+1) (b+1) n k ≤ -lower_form a b n k :=
    by exact_mod_cast h
  rw [←Int.natCast_mul] at h'
  omega

theorem den_first_le (ha : 0 < a) (hb : 0 < b) (h : k < n) :
    den a b 1 0 * den (a+1) (b+1) 1 0 ≤ den a b n k * den (a+1) (b+1) n k := by
  have h₁ : 1 ≤ n := by omega
  exact Nat.mul_le_mul
    (Nat.le_of_dvd (den_pos hb) (dvd_trans (dvd_pow_self _ (by omega : n ≠ 0)) (first_dvd ha hb h)))
    (Nat.le_of_dvd (den_pos (Nat.succ_pos b))
      (dvd_trans (dvd_pow_self _ (by omega : n ≠ 0)) (first_dvd (Nat.succ_pos a) (Nat.succ_pos b) h)))

/-- All larger first orders with smaller second order are worse for the lower test. -/
theorem lower_first (ha : 4 ≤ a) (lt : a < b) (h : k < n) (hn : 1 < n) :
    (lower_form a b 1 0).natAbs < (lower_form a b n k).natAbs := by
  by_cases hk : k = 0
  · subst k
    exact lower_strict lt (by omega) hn
  exact lt_of_lt_of_le (first_lt_den (by omega) lt) <|
    (den_first_le (by omega) (by omega) h).trans (den_le_lower ha (by omega) (by omega))

theorem lower_improves (ha : 4 ≤ a) (lt : a < b) (pos : 0 < n+k)
    (good : (lower_form a b n k).natAbs < (lower_form a b 1 0).natAbs) :
    n ≤ k ∧ den a b n k * den (a+1) (b+1) n k <
      den a b 1 0 * den (a+1) (b+1) 1 0 := by
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    exact (not_lt_of_ge ((lower_strict lt (by omega)).monotone (show 1 ≤ n by omega))) good
  have h := lt_of_le_of_lt (den_le_lower ha (by omega) hk)
    (good.trans (first_lt_den (by omega) lt))
  exact ⟨le_of_not_gt (fun e => (not_lt_of_ge (den_first_le (by omega) (by omega) e)) h), h⟩

theorem power_lower (ha : 4 ≤ a) (hb : 0 < b) :
    2^k ≤ (lower_form a b n k).natAbs + 1 := by
  have h := loss_bound (k:=k) (n:=n) (show 0 < a by omega) hb
  have h₁ := pow_le_one₀ (by positivity) (cost ha) (n:=k)
  have h₂ : (2:ℝ)^k - 1 ≤ loss a b n k := by linarith only [h,h₁]
  have p : 1 ≤ (den a b n k:ℝ) := by exact_mod_cast den_pos hb
  have q : 1 ≤ (den (a+1) (b+1) n k:ℝ) := by exact_mod_cast den_pos (Nat.succ_pos b)
  have e : (2:ℝ)^k ≤ -(lower_form a b n k:ℝ) + 1 := by
    rw [lower_eq hb, ←sub_le_iff_le_add]
    exact h₂.trans (le_mul_of_one_le_left
      ((sub_nonneg.mpr (one_le_pow₀ (by norm_num))).trans h₂) (one_le_mul_of_one_le_of_one_le p q))
  have e' : (2:ℤ)^k ≤ -lower_form a b n k + 1 := by exact_mod_cast e
  have e₀ : ((2^k : ℕ):ℤ) = (2:ℤ)^k := by norm_cast
  omega

/-- The existential lower test reduces to the initial value and a finite set:
for a target T, one need only try 1 ≤ k ≤ log₂(T+1), 0 ≤ n ≤ k,
with strictly smaller product of reduced denominators. -/
theorem lower_search (ha : 4 ≤ a) (lt : a < b) (T : ℕ) :
    (∃ n k, 0 < n+k ∧ (lower_form a b n k).natAbs ≤ T) ↔
      (lower_form a b 1 0).natAbs ≤ T ∨
      ∃ n k, 0 < k ∧ 2^k ≤ T+1 ∧ n ≤ k ∧
        den a b n k * den (a+1) (b+1) n k < den a b 1 0 * den (a+1) (b+1) 1 0 ∧
        (lower_form a b n k).natAbs ≤ T := by
  constructor
  · rintro ⟨n,k,pos,small⟩
    by_cases h : (lower_form a b 1 0).natAbs ≤ T
    · exact Or.inl h
    have e := lower_improves ha lt pos (small.trans_lt (not_le.mp h))
    exact Or.inr ⟨n,k,by omega,(power_lower ha (by omega)).trans (Nat.add_le_add_right small _),
      e.1,e.2,small⟩
  · rintro (h|⟨n,k,pos,_,_,_,small⟩)
    · exact ⟨1,0,by decide,h⟩
    · exact ⟨n,k,by omega,small⟩

#print axioms lower_first
#print axioms lower_improves
#print axioms lower_search
end ErdosWoods.Three.Benelux.Reduced.Orders
