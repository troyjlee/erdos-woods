import OrdersClock

/-!
# The logarithmic size of all completion periods
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}


namespace Clock
open Filter


theorem assemble (K : Type) [Field K] [NumberField K] (M : Mesh ι) (k : ℕ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ q : ℕ, q.Prime →
      ∀ H : ℝ, c*t ≤ H → 12*finrank ℚ K*H ≤ exp t →
      ∃ C : Clock K (D*q) k (exp (-t)), C.Resolves M D t ∧
        (∀ i, C.level i ≤ c*t) ∧ H ≤ C.peak ∧ C.peak ≤ 12*finrank ℚ K*H := by
  let d : ℝ := finrank ℚ K
  have hd : 1 ≤ d := by unfold d;exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  let a := 13*((k:ℝ)+3) + 2*d + 3
  have ha : 0 < a := by unfold a;linarith [Nat.cast_nonneg (α:=ℝ) k]
  let b := 12*d+1
  have hb : 1 ≤ b := by unfold b;linarith
  let c := b^(k+1)*a
  have hc : 0 < c := mul_pos (pow_pos (by linarith) _) ha
  refine ⟨c,hc,?_⟩
  filter_upwards [clocks K k hD,eventually_ge_atTop 1,eventually_ge_atTop M.high,
    eventually_ge_atTop (Runs.threshold K D)] with t ht ht₁ ht₂ ht₃
  intro q hq H hH hu
  have ht₀ : 0 ≤ t := by linarith
  have hl₀ : 13*t*((k:ℝ)+3) ≤ a*t := by
    unfold a
    nlinarith only [ht₀,mul_le_mul_of_nonneg_right hd ht₀]
  have hlo (i : ℕ) : a*t ≤ b^i*(a*t) := by
    exact le_mul_of_one_le_left (mul_nonneg ha.le ht₀) (one_le_pow₀ hb)
  have hc' : b^(k+1)*(a*t) = c*t := (mul_assoc ..).symm
  let w : Option (Fin (k+1)) → ℝ
    | none => H
    | some j => b^j.val*(a*t)
  have hmin (i) : 13*t*((k:ℝ)+3) ≤ w i := by
    cases i with
    | none => exact hl₀.trans ((hlo _).trans (hc'.trans_le hH))
    | some j => exact hl₀.trans (hlo j.val)
  have hmax (i : Fin (k+1)) : 12*d*w (some i) ≤ c*t := by
    have h : 12*d*b^i.val ≤ b^(k+1) := by
      rw [mul_comm]
      refine le_trans ?_ (pow_le_pow_right₀ hb i.isLt)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (show 12*d ≤ b by unfold b;linarith)
        (by positivity)
    rw [←hc']
    exact (mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right h (by positivity))
  have hmax' (i) : 12*finrank ℚ K*w i ≤ exp t := by
    cases i with
    | none => exact hu
    | some j => exact (hmax j).trans (hH.trans ((le_mul_of_one_le_left
      (le_trans (mul_nonneg hc.le ht₀) hH) (show 1 ≤ (12:ℝ)*finrank ℚ K by change 1 ≤ 12*d;linarith)).trans hu))
  obtain ⟨C,h⟩ := ht q w hq hmin hmax'
  refine ⟨C,⟨?_,?_⟩,fun i => (h (some i)).2.trans (hmax i),h none⟩
  · refine le_trans ?_ (h (some 0)).1
    change 2*M.high+1 ≤ b^0*(a*t)
    rw [pow_zero,one_mul]
    unfold a
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  intro j
  have hl : M.high + d*(Runs.threshold K D+t) ≤ a*t := by
    unfold a
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  refine le_trans (add_le_add_left (add_le_add_left (h (some j.castSucc)).2 _)
    (d*(Runs.threshold K D+t))) (le_trans ?_ (h (some j.succ)).1)
  change 12*d*(b^j.val*(a*t)) + M.high + d*(Runs.threshold K D+t) ≤ b^(j.val+1)*(a*t)
  have hp := hl.trans (hlo j.val)
  rw [pow_succ]
  unfold b at *
  linarith only [hp]

#print axioms assemble
end Clock
end ErdosWoods.Comparison.Orders.Tree.Tiling
