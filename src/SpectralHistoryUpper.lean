import SpectralSession
import SpectralDeterminant

/-!
# Bounding arbitrary histories by contact and determinant costs
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open NumberField OAI.NumberTheory.Beal.Jets
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    {P : Prism p K} {D : Slot p K → Pairing P.R} {L : List (Slot p K)}
    {M : Pairing P.R} {x : ℝ} {f : ℕ → ℝ}

theorem History.upper (h : History P D L M x f) (hD : ∀ i, P.ev i (D i).det ≠ 0) :
    x ≤ interaction P L + (L.map (depthShift P D)).sum := by
  induction h with
  | start => simp
  | @append L T x y i M A B past k ih =>
    rw [interaction_cons,List.map_cons,List.sum_cons,first]
    linarith only [ih,k.diag_sum past.basis (hD i),P.w_nonneg i ((M*A) 1 1)]

#print axioms History.upper
end ErdosWoods.Comparison.Orders.Symmetric
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)

open ErdosWoods.Comparison.Orders.Symmetric (History)
open Haar (sample sampleShift)
variable (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (Ω : Band)

open ErdosWoods.Comparison.Orders.Symmetric (interaction depthShift)
variable {x x' : ℝ}

def peakDepth (f : Weight A E) (x : ℝ) :=
  ((enumerate v A f x).map (depthShift D.Q (r.plainAt v D s x))).sum +
    (enumerate v A f x).length *
      ((v.resPrime.val:ℝ) * flagRate (Row.ratio y j) v.resPrime.val / 2)

theorem peakDepth_eq (f : Weight A E) (he : A.hits v.resPrime x = A.hits v.resPrime x') :
    r.peakDepth v A D f x = r.peakDepth v A D f x' := by
  have hl : enumerate v A f x = enumerate v A f x' := by rw [enumerate,enumerate,he]
  unfold peakDepth
  rw [enumerate_sum,enumerate_sum,he,hl]
  refine congrArg (· + _) (sum_congr rfl fun g _ =>
    sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_)
  rw [r.depth_det v A D g (show i ∈ A.hits v.resPrime x I by rwa [he]),r.depth_det v A D g hi]

theorem below_peak (f : Weight A E) (hx : x ≤ (v.resPrime.val:ℝ))
    (T : ShiftAt (Row.ratio y j) v.resPrime x) :
    ((enumerate v A f x).map (depthShift D.Q (r.tappedAt v D T s))).sum ≤
      r.peakDepth v A D f x := by
  rw [r.depth_total v D,peakDepth]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (flagRate_nonneg _ v.resPrime.prop)) (by norm_num))
    (Nat.cast_nonneg _))

namespace Sampled
variable {r v D Ω} (L : r.Sampled v D Ω s)

theorem upper (b : Jet.Initial D.Q) (hx : (sample Ω:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) :
    L.x ≤ interaction D.Q (enumerate v A (r.primaries A) (sample Ω)) +
      r.peakDepth v A D (r.primaries A) (sample Ω) := by
  obtain ⟨M,f,h⟩ := L.hist
  have h₁ := h.upper (L.symmetric A (fun _ => 0) 0 b).turned_det
  have hp := r.request_perm v A hx.1
  rw [interaction_perm D.Q hp,(hp.map _).sum_eq] at h₁
  exact h₁.trans (add_le_add le_rfl (r.below_peak v A D _ hx.2.le (sampleShift _ _ Ω)))

#print axioms upper
end Sampled
end ErdosWoods.Comparison.Orders.Radicals
