import SelectedCascadeRadii

/-!
# Transfer from the original power sensors

We use the penalty shift and the debit bound of OpenAI's
`PowerPrice.Empirical`. At the modified place we use the joint
simulation price, while the penalty debit only involves the original trial.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice Filter Topology

namespace Beam
variable {K A S J X : Type} [Field K] [NumberField K] [Field A] [Fintype S]
  {e : K →+* A} {P : Gauss.System e} {ι : S → Type} [∀ s, Fintype (ι s)]

private lemma estimate {I : Type} [Fintype I] [Nonempty I]
    {b κ q d c p a z z' W : ℝ} {M c' : I → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : (𝔼 i, M i) ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub

variable [Fintype X] [Nonempty X] {R : Rig A X ι}
  {Q : ∀ s, ι s → ℝ} {m : S → ℝ} {α : ℝ}
  {b κ q a : ℝ} {hb : 0 < b} {hk : 0 < κ}
  {B : (K →+* ℂ) → Body P.cold.lab X}

def high (R : Rig A X ι) (P : Gauss.System e) (B : Body P.cold.lab X) :=
  (Deform.seen R.trial P B).cost R.env

variable [Costs] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem Ready.empirical (hp : Core P) (h : Ready Q m α R P hb hk B a)
    (V : Finset (FinPlace K)) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (PowerPrice.wt Q b) 0 ≤
      (𝔼 σ, (high R P (B σ) - R.cold P (PowerPrice.wt Q b))) +
      κ/b * R.trial.dim + κ*a + (1+q+∑ v ∈ V, v.place.weight) *
        R.drop P (PowerPrice.wt Q b) (charges m α b (κ/(1+q))) := by
  obtain ⟨D,ρ,W,Q',M,J,hJ,hn,tw,hm,h⟩ := h
  obtain ⟨ho,hc⟩ := h q hq
  have hw (p : PriceAt P.B) (h : Good P.arena p) (f) :
      W.pull.trial.price P.arena p (PowerPrice.extend X (PowerPrice.wt W.score b) f) =
        R.trial.price P.arena p (PowerPrice.extend X (PowerPrice.wt Q b) f) :=
    W.pull.price_eq h (W.direct hb f) (W.inverse hb f)
  have hL {v : FinPlace K} {t : ℝ} (f) :
      (P.loss W.pull.trial (PowerPrice.extend X (PowerPrice.wt W.score b) f) : P.Ω v t → ℝ) =
        P.loss R.trial (PowerPrice.extend X (PowerPrice.wt Q b) f) := by
    funext s
    simp only [Gauss.System.loss,Gauss.System.coldPrice,hw _ hp.cold_good,hw _ (hp.good s)]
  have paid := Deform.pay hp ho hc V
  simp only [state,hL,Gauss.System.coldPrice,hw _ hp.cold_good] at paid
  exact estimate hb hk hm
    (R.debit_transfer (valid hp) V (div_pos hk hb) _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    paid

#print axioms Ready.empirical
end Beam
end ErdosWoods.Comparison.Orders.Cascade
