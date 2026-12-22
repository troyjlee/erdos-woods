import OrdersLadderCost
import OrdersPeriodsExist

/-!
# Existence of nested single-label runs and completion bands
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


namespace Ladder
variable (A : Ladder K D M P r δ)


theorem build (M : Mesh ι) (P : Fin (k+1) → Finset ι) (a : Gal(K/ℚ))
    (hD : 0 < D) (hq : q.Prime) (ht : 0 ≤ t) (h₀ : 2*M.high+1 ≤ r 0)
    (h : ∀ j : Fin k, r j.castSucc + M.high + finrank ℚ K * (Runs.threshold K D + t) ≤
      r j.succ) :
    ∃ A : Ladder K (D*q) M P r (exp (-t)),
      (∀ j x, (A.R j).label x = a) ∧
      1 ≤ residual M P r 0 - M.high := by
  have hfit (i : Fin k) := Runs.fit hD hq ht
    (B:=residual M P r i.succ - residual M P r i.castSucc)
    (by unfold residual;linarith only [h i,M.payment_nonneg (P i.castSucc),M.payment_le (P i.succ)]) a
  choose R hn hlabel hbelow habove using hfit
  have hs : 1 ≤ residual M P r 0 - M.high := by
    unfold residual
    linarith only [h₀,M.payment_le (P 0)]
  exact ⟨⟨by linarith,R,hn,hbelow,habove⟩,hlabel,hs⟩

theorem lower (h : 1 ≤ residual M P r 0 - M.high) (x : A.Piece) :
    log 2 ≤ (A.base x).len := by
  rcases x with _|⟨j,u⟩
  · rw [base,segment_len]
    exact le_trans (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (by linarith)
  rw [base,segment_len]
  exact ((A.R j).atIndex u.1).digits.lower u.2

theorem count (h : 1 ≤ residual M P r 0 - M.high) :
    (Fintype.card A.Piece:ℝ) * log 2 ≤ A.size := by
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => A.lower h x

theorem tail_cover (i : Fin k) (x : (A.R i).Index)
    {a : ℝ} (ha : 0 < a) (he : 0 ≤ ε) :
    Profile.Covers (Fintype.card (Width.Res (((A.R i).atIndex x.1).digits.place x.2)))
      (displayed (A.base (some ⟨i,x⟩)) t a ha he) := by
  apply whole (by exact_mod_cast (Fintype.one_lt_card (α:=Width.Res _))) ha he
  rw [base,segment_len]
  exact le_rfl

theorem plans :
    ∃ (u : Fin (k+1) → ι → ℝ) (v : Fin (k+1) → A.Piece → ℝ),
      ∀ i, M.Beds (P i) A.base (A.active i) (u i) (v i) := by
  choose u v h using fun i => M.beds (P i) A.base (A.active i)
  exact ⟨u,v,h⟩

#print axioms build
#print axioms tail_cover
end Ladder
end ErdosWoods.Comparison.Orders.Tree.Tiling
