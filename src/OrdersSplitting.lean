import OrdersSplitBase

/-!
# Complete splitting with a large finite exclusion list

For every large R find a free orbit over a prime with log in
[R,12[E:ℚ]R], even after excluding an arbitrary list of exp(R) primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

open Finset

namespace Progression
variable (v : FinPlace K) {n j i : ℕ}

open Filter

theorem available (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, 8 * finrank ℚ K * S.card < n →
      ∃ v : FinPlace K, Free v ∧ v.resPrime.val ∉ S ∧ v.resPrime.val ≤ n^(4*finrank ℚ K) := by
  obtain ⟨z,hz⟩ := generator K
  have hf := eventually_cofinite.mp (good hz)
  let T := hf.toFinset
  filter_upwards [eventually_ge_atTop 4, eventually_gt_atTop (8*T.card),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (house (z:K)))]
      with n hn ht hnz
  intro S hS
  have hT : 4 * (T ∪ over K S).card < n := by
    have h := card_union_le T (over K S)
    rw [mul_assoc] at hS
    have := over_card K S
    omega
  have hd : ∀ w : FinPlace K, w.abv (1:ℕ) ≠ 1 → ∀ i, w.abv (cloud z n i:K) = 1 := by simp
  obtain ⟨w,hw,i,hi,hm⟩ := escape (by omega) hT (shift z) hd (fun _ => bounded hn hnz)
  rw [mem_union,over_mem,not_or] at hw
  have hu : Unmixed w z := not_not.mp (fun h => hw.1 (hf.mem_toFinset.mpr h))
  have hnz' : cloud z n i ≠ 0 := by
    have h := (bounded hn hnz hi Classical.ofNonempty).1
    intro he; rw [he] at h
    simp at h
    have : 0 < n := by omega
    exact h.not_gt (by positivity)
  exact ⟨w,free hu (i:=2*n^3+i) hm,hw.2,under_prime w hnz'
    (fun σ => (bounded hn hnz hi σ).2) hm⟩

theorem split_frequently (K : Type) [Field K] [NumberField K] :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℕ, (S.card:ℝ) ≤ exp R →
      ∃ v : FinPlace K, Free v ∧ v.resPrime.val ∉ S ∧
        R ≤ log v.resPrime.val ∧ log v.resPrime.val ≤ 12*finrank ℚ K*R := by
  have hA := available K
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  filter_upwards [tendsto_exp_atTop.eventually
    (eventually_ge_atTop (max (N:ℝ) (25*finrank ℚ K+2)))] with R hR
  obtain ⟨hN',he⟩ := max_le_iff.mp hR
  have hx : 2 ≤ exp R := by linarith [Nat.cast_nonneg (α:=ℝ) (finrank ℚ K)]
  intro S hS
  let m := ⌈exp R⌉₊
  let n := ⌈exp R ^ 2⌉₊
  have hn : exp R ^ 2 ≤ n := Nat.le_ceil _
  have hn' : N ≤ n := by exact_mod_cast (hN'.trans ((le_self_pow₀
    (show 1 ≤ exp R by linarith) (show 2 ≠ 0 by decide)).trans hn))
  have hs : (((S ∪ range m).card):ℝ) ≤ 3*exp R := by
    have h := Nat.ceil_lt_add_one (exp_pos R).le
    have hc := card_union_le S (range m)
    rw [card_range] at hc
    have hc' : ((S ∪ range m).card:ℝ) ≤ S.card + (m:ℝ) := by exact_mod_cast hc
    dsimp [m] at *
    linarith only [hc',hx,h,hS]
  have hlt : (8:ℝ)*finrank ℚ K*(S ∪ range m).card < n := by
    have h : (24:ℝ)*finrank ℚ K < exp R := by
      linarith [Nat.cast_nonneg (α:=ℝ) (finrank ℚ K)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity))
      ((show (8:ℝ)*finrank ℚ K*(3*exp R) < exp R^2 by
        linarith only [mul_lt_mul_of_pos_right h (exp_pos R)]).trans_le hn)
  obtain ⟨w,hw,hs',hp⟩ := hN n hn' (S ∪ range m) (by exact_mod_cast hlt)
  rw [mem_union,not_or,mem_range,not_lt] at hs'
  have hp₀ : exp R ≤ w.resPrime.val :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hs'.2)
  have hpos : 0 < (w.resPrime.val:ℝ) := (exp_pos R).trans_le hp₀
  refine ⟨w,hw,hs'.1,?_,?_⟩
  · exact (le_log_iff_exp_le hpos).mpr hp₀
  have hn'' : (n:ℝ) ≤ exp (3*R) := by
    rw [show (3:ℝ)*R = ↑(3:ℕ)*R by norm_num, exp_nat_mul]
    exact (Nat.ceil_lt_add_one (sq_nonneg (exp R))).le.trans (by
      nlinarith only [mul_nonneg (sq_nonneg (exp R)) (sub_nonneg.mpr hx),hx])
  have hp' : (w.resPrime.val:ℝ) ≤ (n:ℝ)^(4*finrank ℚ K) := by exact_mod_cast hp
  apply (log_le_iff_le_exp hpos).mpr
  refine (hp'.trans (pow_le_pow_left₀ (by positivity) hn'' _)).trans_eq ?_
  rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

#print axioms split_frequently
end Progression
end ErdosWoods.Comparison.Orders.Tree
