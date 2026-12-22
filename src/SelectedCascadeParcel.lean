import SelectedCascadeCoupon
/-! A common receiving condition for a recurrence or a frozen root. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


open Matrix
namespace Plot
variable {C : Plot S T Δ} {z : Point Δ N → Batch R} {s : Sector} {t b : ℝ}
  {p : Batch R → Prop}

structure Sink (C : Plot S T Δ) (z : Point Δ N → Batch R) (s : Sector) (t b : ℝ)
    (p : Batch R → Prop) : Prop where
  zero : p 0
  add : ∀ {u v}, p u → p v → p (u+v)
  copy : ∀ (e : Hop Δ N) {a q}, P.sector e.1 = s → (board P Δ).age (src e) = t →
    Local R e.1 e.2 a → Clean L R.env (P.sector e.1) a → Tiny L q (b + 4*C.U) →
    p (constant R q * a)
  pass : ∀ j {q}, (board P Δ).tag j = s → (board P Δ).age j + 1 = t →
    Tiny L q (b + C.amount j + 4*C.U) → p (constant R q * z j)

namespace Sink
variable (h : Sink C z s t b p)
include h

theorem sum {I : Type} {f : I → Batch R} {a : Finset I} (h' : ∀ i ∈ a, p (f i)) :
    p (∑ i ∈ a, f i) :=
  sum_induction _ _ (fun _ _ => h.add) h.zero h'

theorem taps {Q : Matrix (Point Δ N) (Point Δ N) (Scalars L)}
    {y : Point Δ N → Batch R} {i q} (hy : Base R Δ y)
    (hg : ∀ i j, Q i j ≠ 0 → (board P Δ).Colocated i j)
    (hu : ∀ i j, Tiny L (Q i j) 0)
    (he : P.sector (i : Hop Δ N).1 = s) (ht : (board P Δ).age (src i) = t)
    (hq : Tiny L q (b + 4*C.U)) :
    p (constant R q * ((Q.map (constant R)) *ᵥ y) (src i)) := by
  simp only [mulVec,dotProduct,mul_sum,map_apply]
  apply h.sum
  intro j _
  by_cases hh : Q (src i) j = 0
  · simpa only [hh,map_zero,zero_mul,mul_zero] using h.zero
  have hv := hg _ _ hh
  rw [←mul_assoc,←map_mul]
  cases j using tip_cases with
  | ht d =>
    exact (hv.symm.internal rfl).elim
  | hs e =>
    have hs : (board P Δ).tag (src e) = s := hv.tag.symm.trans he
    exact h.copy e hs (hv.age.symm.trans ht) (hy.local' e) (hy.clean e)
      ((hq.mul (hu _ _)).mono (by simp))

end Sink

#print axioms Sink.taps
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
