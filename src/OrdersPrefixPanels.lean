import OrdersPrefixCost

/-!
# Calibrated packet charge, after any nonzero arithmetic multiplier
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe

theorem nonzero (P : Prism v.resPrime K) {q : 𝓞 K} (hq : q ≠ 0)
    (i : Jets.Slot v.resPrime K) : P.ev i (P.of q) ≠ 0 := by
  rw [P.ev_of, map_ne_zero_iff _ i.2.injective]
  exact_mod_cast hq

variable {α : Type}

namespace Panels
variable (R : Panels (v := v) P α)
theorem tapped_after (q : 𝓞 K) (hq : q ≠ 0) (T : Frame Z.series P b) (I : Sector) (n : ℕ)
    (A : Pairing (𝓞 K)) (B : Pairing P.R)
    (ha : A.map P.of * B = 1) (hb : B * A.map P.of = 1)
    (s : Jets.Slot v.resPrime K) (z : α → Fin 2 → P.R)
    (ht : ∀ a ∈ R.parts, ∀ k, P.isTeich (z a k))
    (hn : ∀ a ∈ R.parts, ∀ k, z a k ≠ 0)
    (d : Rows n → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hz : ∀ a ∈ R.parts, ∀ k : Rows n, P.w s (monomial (z a) k) ≤ (R.band a).lo * d k)
    (x : α → ℝ) (hx : ∀ a ∈ R.parts, ∃ N y,
      History P (R.moved B z a) (R.main a) N (x a) y)
    (t : α → ℝ)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hu : ∀ a ∈ R.parts, (R.charge B z x n a + prefixLoss P (R.main a) (R.offset a) n (P.of q)) ≤ (R.band a).lo * t a)
    (hs : ∀ a ∈ R.parts, ∀ i ∈ R.main a ++ R.offset a, i.1 ≤ b.shifts)
    (hp : ∀ a ∈ R.parts, R.precisionNeeded n a ≤ b.n) :
    ((R.test T I n t).pull (times (Rows n) (v.resPrime.val ^ b.n) q)).defect (listen I (Rows n) (v.resPrime.val ^ b.n) (rho n A) d) ≤
      ∑ a ∈ R.parts, (volumeWeight (R.main a) (R.offset a) n * ((R.band a).len * t a) -
        (R.band a).width * (R.charge B z x n a + prefixLoss P (R.main a) (R.offset a) n (P.of q))) := by
  let E := fun a => flagged T I s (A.map P.of) (z a) n (Strip.rect b (R.band a) (t a))
  rw [test,pull_finset_sup,pull_finset_sup]
  have hbnd : R.parts.sup E ≤ listen I (Rows n) (v.resPrime.val ^ b.n) (rho n A) d :=
    Finset.sup_le fun a ha' => flag_le T I s A (z a) d (hf a ha').onBand hd (hz a ha')
  refine le_trans (defect_mono le_rfl hbnd) ((defect_finset_sup _ _ _).trans ?_)
  refine Finset.sum_le_sum fun a ha' => le_of_eq ?_
  have simple := show (Strip.rect b (R.band a) (t a)).Simple from
    ⟨R.base,R.period,(hf a ha').onBand.mono (R.under a ha')⟩
  have ne := shifted_det (R.matrix a) (R.det a ha') ha (z a) (ht a ha') (hn a ha')
  obtain ⟨_,_,hy⟩ := hx a ha'
  dsimp only [E]
  rw [at_flag_prefix T I simple s q ha hb (z a) (ht a ha') (hn a ha'), ← (hf a ha').area]
  exact ((measured_prefix T I (nonzero P hq) hy ne (hs a ha') (hp a ha')).measure
    (high_rect (hf a ha') (hu a ha'))).2

end Panels
#print axioms Panels.tapped_after
end ErdosWoods.Comparison.Orders.Jet
