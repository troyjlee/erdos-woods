import SelectedCascadeReserve
/-! Corrections to an initial row. They include terms from later nodes
    in other columns, since an emitted row can still appear in the
    symmetric matrix propagated by the quadratic recursion. -/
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


inductive Spur (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ) (d : Δ) :
    Batch R → Prop where
  | zero : Spur C R z d 0
  | add {a b} : Spur C R z d a → Spur C R z d b → Spur C R z d (a+b)
  | side (e : Δ) (j : Fin N) {q b}
      (h : P.sector e = P.sector d) (he : P.start d = P.start e - j.val)
      (hi : j.castSucc ≠ 0) (hw : (P.band e j).lo < (P.base d).lo)
      (hb : 0 < b) (hu : Tiny L q b) : Spur C R z d (amplify L q (z e j.castSucc))
  | letter (e : Δ) (j : Fin N) {q a}
      (h : P.sector e = P.sector d) (ht : P.start d + 1 ≤ step P e j.castSucc)
      (hu : Tiny L q (4*C.U)) (ha : Local R e j a) (hc : Clean L R.env (P.sector e) a) :
      Spur C R z d (amplify L q a)
  | path (e : Δ) (j : Fin (N+1)) {q}
      (h : P.sector e = P.sector d) (ht : P.start d ≤ step P e j)
      (hu : Tiny L q (C.lock (P.start d) e j)) : Spur C R z d (amplify L q (z e j))

variable {C : Plot S T Δ} {z : Wave R Δ} {d : Δ}

omit [Finite X] [Nonempty X] in
theorem Spur.sum {α : Type} {s : Finset α} {a : α → Batch R}
    (h : ∀ j ∈ s, Spur C R z d (a j)) : Spur C R z d (∑ j ∈ s, a j) :=
  sum_induction _ _ (fun _ _ => add) zero h

omit [Finite X] [Nonempty X] in
theorem Spur.clean {a} (h : C.Spur R z d a) (hz : C.Train R z) :
    Clean L R.env (P.sector d) a := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | side e j h _ _ _ hb hu => rw [← h]; exact .scale hu hb (hz.clean ..)
  | path e j h _ hu =>
    rw [← h]
    exact .scale (hu.mono (C.hold ..)) (by linarith [C.positive]) (hz.clean ..)
  | letter e j h _ hu _ hc => rw [← h]; exact .scale hu (by linarith [C.positive]) hc

variable [Profiles] {V : World L.series} {x : V.Val R.Data}

theorem Spur.hear {a} (h : C.Spur R z d a) (hz : C.Train R z)
    (hn : 0 < N) (hl : R.live = true) (hs : V.Sees (Ladder.seed R) x)
    (hw : C.Watch R z V x d) :
    Heard R.env V x (P.sector d) (C.lead d).initial a := by
  have hu' : 0 < 4 * C.U := by linarith [C.positive]
  have he (r : ℝ) (_ : 0 < r) :
      (C.lead d).initial r ≤ C.shade d r + (4*C.U)/r :=
    sub_le_iff_le_add.mp (le_max_right ..)
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb

  | side e j hy ht hi hv hb hu => exact hw.mix hz hl hs hb hu ht hi hv hy
  | path e j hy ht hu =>
    rw [← hy]
    exact .along (hu.mono (C.hold ..)) hu' (C.lead d).radial_initial (C.radial_shade d) he
      (hz.observe hs hn hw ht)
  | letter e j hy ht hu ha hc =>
    rw [← hy]
    exact .along hu hu' (C.lead d).radial_initial (C.radial_shade d) he
      (listen_local hs ha hc (C.radial_shade d) (fun _ hr => C.shade_le hn (le_trans (le_add_of_nonneg_right one_pos.le) ht) hr))

#print axioms Spur.hear
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
