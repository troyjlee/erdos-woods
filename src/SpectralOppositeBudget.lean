import SpectralPredictedBalance

/-!
# Candidate endpoint predictions and the two matched rebates
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

variable {A : Type} [Fintype A] (q : A → R → ℕ) (f : A → R ≃ R)
  (B : A → Matrix R R (𝓞 E)) (h : R → ℝ) (H ε G : ℝ)

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
variable {M S q f B h H ε G} {Q : R → ℕ}
  {N : ℕ} (P : Auxiliary.Pool R N) (c : Fin (N^2))

namespace Opposite
variable (d : Opposite M S q f B h H ε G Q) (w : A → ℝ)

variable (D : Opposite M S q f B h H ε G (fun j => (P.Q (c,j)).val))
  (hh : Antitone h)

def logs (M : Matrix R R (𝓞 E)) (S : R → ℝ) (i : R) :=
  ∑ σ : E →+* ℂ, gs (weighted M S σ) earlier i

theorem sum_logs (hm : M.det = 1) (hs : ∀ i, 0 < S i) :
    ∑ i, logs M S i = Module.finrank ℚ E * ∑ i, log (S i) := by
  unfold logs
  rw [sum_comm]
  simp only [fun σ => weighted_sum M S σ hm hs,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]

def extra (ε : ℝ) (h : R → ℝ) (H : ℝ) (E : Type) [Field E] [NumberField E] :=
  credits (fun _ => Module.finrank ℚ E * ε) h H

def primeCost (E : Type) [Field E] [NumberField E] (j : R) :=
  Module.finrank ℚ E * log (P.Q (c,j)).val

theorem budget (hm : M.det = 1) (hs : ∀ i, 0 < S i)
    (hw : ∀ x, 0 ≤ w x) {m : ℕ} (hq : ∀ x j, q x j ≤ m)
    (hg : (discr E).natAbs ≤ N)
    (hc : Module.finrank ℚ E * ∑ i, log (S i) = ∑ i, load q f w i) (b : ℝ) :
    forward (logs M S) (load q f w) h b +
      backward (logs M S) h H b (primeCost P c E) (Module.finrank ℚ E * ε) ≤
      commonShift R H b + 2*(D.jetTotal w m + D.resTotal P c hh) + extra ε h H E :=
  balance_le _ _ _ _ _ _ _ ((sum_logs hm hs).trans hc)
    (D.jets w hw hq) (D.residues P c hh hg)

#print axioms budget

end Opposite

end ErdosWoods.Comparison.Orders.Metric
