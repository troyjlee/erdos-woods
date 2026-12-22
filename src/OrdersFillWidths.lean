import OrdersRunBank

/-!
# Uniform width fitting for the single-label filler groups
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


variable {D q n : ℕ} {B ε : ℝ}


namespace Runs

def threshold (K : Type) [Field K] [NumberField K] (D : ℕ) :=
  log (6*(finrank ℚ K:ℝ)*(D*(discr K).natAbs:ℕ))

theorem fit (hD : 0 < D) (hq : q.Prime)
    {t : ℝ} (ht : 0 ≤ t) (hl : (finrank ℚ K:ℝ)*(threshold K D + t) ≤ B)
    (a : Gal(K/ℚ)) :
    ∃ R : Runs K (D*q), 1 < R.multiplier ∧ (∀ x, R.label x = a) ∧
      ∑ x, R.length x ≤ B ∧ B ≤ (∑ x, R.length x) + exp (-t) := by
  let e := finrank ℚ K
  let A := D * (discr K).natAbs
  have he : 0 < e := Module.finrank_pos
  have he' : 0 < (e:ℝ) := by positivity
  have hd : 0 < A := Nat.mul_pos hD (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hb : 6*e*A ≤ exp (-t)*exp (B/e) := by
    rw [←exp_add,←log_le_iff_le_exp (by positivity)]
    have h : threshold K D + t ≤ B/e :=
      (le_div_iff₀ he').mpr (by rw [mul_comm];exact hl)
    change threshold K D ≤ -t+B/e
    linarith only [h]
  have hx : 6*A ≤ exp (B/e) := by
    refine le_trans ?_ (hb.trans (mul_le_of_le_one_left (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
    have h₁ : 1 ≤ (e:ℝ) := by exact_mod_cast he
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (by positivity)
  obtain ⟨n,hn,hA,hq',h₁,h₂⟩ := Filler.nominal he hd hq hx (exp_pos _) hb
  have hc : n.Coprime (D*q*(discr K).natAbs) := by
    rw [mul_right_comm]
    exact Nat.coprime_mul_iff_right.mpr ⟨hA,hq'⟩
  obtain ⟨R,hm,hr⟩ := factor hn hc a
  exact ⟨R,hm.symm ▸ hn,hr,by rw [price,hm];exact h₁,by rw [price,hm];exact h₂⟩

#print axioms fit
end Runs
end ErdosWoods.Comparison.Orders.Tree
