import OrdersPhased

/-!
# An explicit common precision for phase placement

The approximation error is exp(-t) for logarithmic periods between
a sufficiently large multiple of t and exp(t).
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}
open NumberField Module OAI.NumberTheory.Transcendence.Arith Filter
variable [Fintype ι] {K : Type} [Field K] [NumberField K]


private def resolution (t : ℝ) := ⌈exp (8*t)⌉₊

private theorem size_bound (ht : 1 ≤ t) (n : ℕ) :
    (2*resolution t+1:ℝ)^n ≤ exp (12*t*n) := by
  rw [mul_comm _ (n:ℝ),exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h : (resolution t:ℝ) < exp (8*t)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have he : 1 ≤ exp (8*t) := one_le_exp (by linarith)
  have h' : 5 ≤ exp (4*t) := by linarith [add_one_le_exp (4*t)]
  rw [show 12*t = 8*t+4*t by ring,exp_add]
  linarith only [h,he,mul_le_mul_of_nonneg_left h' (exp_pos (8*t)).le]

private theorem precision (ht : 1 ≤ t) {n : ℕ} (hn : (n:ℝ) ≤ t) :
    exp (-4*resolution t*exp (-2*t)^2) < (1/(2*resolution t+1:ℝ))^n := by
  have h : exp (8*t) ≤ (resolution t:ℝ) := Nat.le_ceil _
  rw [one_div,inv_pow]
  apply (lt_inv_comm₀ (exp_pos _) (by positivity)).mpr
  rw [←exp_neg]
  refine lt_of_le_of_lt (size_bound ht n) (exp_lt_exp.mpr ?_)
  have h' : 4*exp (2*t)^2 ≤ 4*resolution t*exp (-2*t)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (show (0:ℝ) ≤ 4 by norm_num)) (sq_nonneg _))
    rw [mul_assoc,←exp_nat_mul,←exp_nat_mul,←exp_add]
    norm_num; ring_nf; exact le_rfl
  have h₂ : 2*t ≤ exp (2*t) := by linarith [add_one_le_exp (2*t)]
  nlinarith only [h',pow_le_pow_left₀ (show 0 ≤ 2*t by linarith) h₂ 2,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ t by linarith),sq_pos_of_pos (show 0 < t by linarith)]

theorem select (K : Type) [Field K] [NumberField K] :
    ∀ᶠ t : ℝ in atTop, ∀ w : ι → ℝ, ∀ S : Finset ℕ,
      (S.card:ℝ) ≤ exp t →
      (∀ i, 13*t*(Fintype.card ι+1:ℝ) ≤ w i) →
      (∀ i, 12*finrank ℚ K*w i ≤ exp t) →
      ∃ f : ι → FinPlace K, (∀ i, Free (f i) ∧ (f i).resPrime.val ∉ S ∧
        w i ≤ period (f i) ∧ period (f i) ≤ 12*finrank ℚ K*w i) ∧
        Moves (fun i => period (f i)) (exp (-t)) := by
  obtain ⟨R,hR⟩ := available_periods (ι:=ι) K
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop R,
    eventually_ge_atTop (Fintype.card ι:ℝ)] with t ht htr hk
  intro w S hc hl hu
  have h₀ (i) : R ≤ w i := htr.trans ((by
      nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)] :
      t ≤ 13*t*(Fintype.card ι+1:ℝ)).trans (hl i))
  have h₁ (i) : (S.card:ℝ)+(2*resolution t+1:ℝ)^Fintype.card ι ≤ exp (w i) := by
    let y := 12*t*(Fintype.card ι:ℝ)
    have hy : 0 ≤ y := by unfold y; exact mul_nonneg (by linarith) (by positivity)
    have h₁' : (S.card:ℝ) ≤ exp (y+t) := hc.trans (exp_le_exp.mpr (by linarith))
    have h₂' := (size_bound ht (Fintype.card ι)).trans
      (exp_le_exp.mpr (show y ≤ y+t by linarith))
    refine (add_le_add h₁' h₂').trans ?_
    rw [←two_mul]
    calc
      _ ≤ exp 1 * exp (y+t) := mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1]) (exp_pos _).le
      _ ≤ _ := by rw [←exp_add,exp_le_exp];unfold y at *; linarith [hl i]
  obtain ⟨f,hf,hi⟩ := hR w S _ h₀ h₁
  refine ⟨f,hf,moves hi (exp_pos (-2*t)) (fun i => period_pos (f i)) (fun i => ?_)
    (precision ht hk)⟩
  refine (mul_le_mul_of_nonneg_left ((hf i).2.2.2.trans (hu i)) (exp_pos (-2*t)).le).trans_eq ?_
  rw [←exp_add]
  congr 1; ring

#print axioms select
end ErdosWoods.Comparison.Orders.Tree.Phase
