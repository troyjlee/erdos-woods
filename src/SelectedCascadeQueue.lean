import SelectedCascadeLoaded
/-! Rescale every pending input to the single query at the level following the new root. -/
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
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}
namespace Plot
open Tape


variable [Profiles] {C : Plot S T Δ} {V : World L.series} {x : V.Val R.Data}
  {d e b : Δ} {i j : Fin N} {k : Fin (N+1)} {z : Wave R Δ}


structure Queue (C : Plot S T Δ) (R : S.Run T L) (d : Δ) where
  key : Δ → Fin (N+1) → L.I → L.B
  exactKey : ∀ e j, Peg L (key e j) (C.lock (P.start d) e j)

namespace Queue
variable (H : Queue C R d)

def waiting (d : Δ) :=
  (univ : Finset (Δ × Fin (N+1))).filter fun u =>
    P.sector u.1 = P.sector d ∧ P.start d ≤ step P u.1 u.2

def fed (z : Wave R Δ) (u : Δ × Fin (N+1)) :=
  amplify L (H.key u.1 u.2) (z u.1 u.2)

def Due (z : Wave R Δ) (V : World L.series) (x : V.Val R.Data) :=
  Weave (Heard R.env V x (P.sector d) (C.bell (P.start d))) (H.fed z)
    (waiting (P:=P) d)

omit [Finite X] [Nonempty X] [Profiles] in
theorem use (hy : P.sector e = P.sector d)
    (ht : P.start d ≤ step P e k) {q : L.I → L.B} {c : ℝ}
    (hu : Tiny L q c) (hq : C.lock (P.start d) e k < c) :
    H.Due z V x (amplify L q (z e k)) := by
  have hh := H.exactKey e k
  rw [← hh.cancel (z e k),←amplify_mul]
  exact .use (e,k) (mem_filter.mpr ⟨mem_univ _,hy,ht⟩)
    ⟨c + -C.lock (P.start d) e k,by linarith,hu.mul hh.inv.tiny⟩

omit [Finite X] [Nonempty X] [Fintype J] [Profiles] in
include C in
theorem after (he : P.start d < step P e k) :
    P.start d + 1 ≤ step P e k := by
  simpa [step] using C.gap d e 0 k (by simpa [step] using he)

omit [Finite X] [Nonempty X] [Fintype J] [Profiles] in
theorem depth (he : P.start d + 1 ≤ step P e k) (r : ℝ) (hr : 0 < r) :
    C.bell (P.start d) r ≤ (C.lead e).f.level k := by
  refine max_le (C.net.large ..) ?_
  change C.edgeLevel _ - _ ≤ (flow S C.W C.F T e).level _
  rw [level]
  exact (sub_le_self _ (div_nonneg C.positive.le hr.le)).trans
    (sub_le_sub (mul_le_mul_of_nonneg_right he (mul_pos S.pos C.net.pos).le) le_rfl)

omit [Finite X] [Nonempty X] [Fintype J] [Profiles] in
theorem lock_after (he : P.start d < step P e k) :
    C.lock (P.start d) e k = 6*C.U := by simp [lock,he.ne']

end Queue
#print axioms Queue.use
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
