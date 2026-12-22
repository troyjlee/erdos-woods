import SpectralStepTotals
import SelectedTraceLayout

/-!
# A common trace with arbitrarily small energy on the actual columns

Keep all the prescribed frequency cuts when choosing the trace.
The reciprocal mass, logarithmic length, archimedean rectangles
and scalar prime powers then agree with the four exact terms of
the carry identity. The cutoff is chosen before the prime set.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

variable {H N : ℕ}

open Filter
variable {A t}

theorem Carries.average_eq (h : A.Carries t H N) :
    A.average (fun I => (t I:ℝ)) = Trace.mass H N :=
  h.span (fun z => 1/z)

theorem Carries.logarithmic_eq (h : A.Carries t H N) :
    A.logarithmic (fun I => (t I:ℝ)) = Trace.length H N := by
  have he := h.span (fun z => -log z)
  simp only [neg_sub_neg] at he
  unfold logarithmic
  exact (sum_congr rfl (fun (I : A.Piece) _ =>
    congrArg (fun c => (t I:ℝ)*c) (log_div I.val.hi_pos.ne' I.val.pos.ne'))).trans he

def charge (A : Layout s) (t : A.Piece → ℕ) (H N : ℕ) (B : Finset ℕ) :=
  A.arch t + A.logarithmic (fun I => (t I:ℝ)) * A.average (fun I => (t I:ℝ)) -
    ∑ p ∈ B, Trace.localContact H N A.last p

theorem Carries.charge_eq (h : A.Carries t H N) {B : Finset ℕ} (hB : Trace.Covers B H N) :
    A.charge t H N B = Trace.energy H N := by
  rw [charge,h.arch_eq,h.logarithmic_eq,h.average_eq,Trace.local_sum hB h.large]
  rfl

theorem small_trace (s : Size) (extra : Finset ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (A : Layout s) (t : A.Piece → ℕ),
      0 < N ∧ A.Carries t (limit s) N ∧ A.Narrow ∧ A.Enough t ∧ extra ⊆ A.extra ∧
      ∀ B, Trace.Covers B (limit s) N → |A.charge t (limit s) N B| < ε := by
  have : NeZero (limit s) := ⟨by unfold limit; omega⟩
  obtain ⟨N,hN,hε⟩ := ((eventually_gt_atTop 0).and (Trace.small_energy (limit s) he)).exists
  obtain ⟨A,t,hc,hn,ht,hx⟩ := carry_exists (le_refl (limit s)) hN extra
  exact ⟨N,A,t,hN,hc,hn,ht,hx,fun B hB => by rw [hc.charge_eq hB]; exact hε⟩

#print axioms small_trace
end ErdosWoods.Comparison.Orders.Discount.Layout
