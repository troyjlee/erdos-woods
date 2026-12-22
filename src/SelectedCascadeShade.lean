import SelectedCascadeWatch

/-! An entering column may receive a correction from subsequent nodes
    in the remaining chronology. A single reserve covers every path
    length. -/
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

variable (C : Plot S T Δ)
def shade (d : Δ) (r : ℝ) := max 0 ((C.lead d).initial r - (4*C.U)/r)

omit [Finite X] [Nonempty X] [Fintype J] in
theorem positive : 0 < C.U := by linarith [C.hw,C.reserve]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem radial_shade (d) : Radial 0 (C.shade d) :=
  (C.lead d).radial_initial.tilt (by linarith [C.positive])

variable {C} {d e : Δ} {i j : Fin N} {k : Fin (N+1)}

omit [Finite X] [Nonempty X] [Fintype J] in
theorem floor_le (C : Plot S T Δ) (ht : P.start d ≤ step P e k) :
    (C.lead d).f.level 0 ≤ (C.lead e).f.level k := by
  change (flow S C.W C.F T d).level _ ≤ (flow S C.W C.F T e).level _
  rw [level,level,show step P d 0 = P.start d by simp [step]]
  exact sub_le_sub (mul_le_mul_of_nonneg_right ht (mul_pos S.pos C.net.pos).le) le_rfl

omit [Finite X] [Nonempty X] [Fintype J] in
theorem upfront (C : Plot S T Δ) (hn : 0 < N) (d : Δ)
    {r} (hr : 0 < r) :
    (C.lead d).initial r ≤ (C.lead d).f.level 0 + 2*C.U/r := by
  have h : (C.lead d).f.low 0 r ≤ (C.lead d).f.level 0 + C.U/r :=
    (C.net.hearing d ⟨0, hn⟩).above r hr
  have h' : (C.lead d).initial r ≤ (C.lead d).f.low 0 r + C.W/r :=
    (C.lead d).raised hr
  rw [two_mul,add_div]
  linarith only [h,h',div_le_div_of_nonneg_right
    (by linarith [C.reserve] : C.W ≤ C.U) hr.le]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem shadow (C : Plot S T Δ) (hn : 0 < N)
    (ht : P.start d ≤ step P e k) {r} (hr : 0 < r) :
    C.shade d r ≤ max 0 ((C.lead e).f.level k - 2*C.U/r) := by
  refine max_le_max le_rfl ?_
  rw [show 4*C.U = 2*C.U + 2*C.U by ring,add_div]
  linarith only [C.floor_le ht,C.upfront hn d hr]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem shade_le (C : Plot S T Δ) (hn : 0 < N)
    (ht : P.start d ≤ step P e k) {r} (hr : 0 < r) :
    C.shade d r ≤ (C.lead e).f.level k :=
  (C.shadow hn ht hr).trans (max_le (C.net.large e k)
    (sub_le_self _ (div_nonneg (by linarith [C.positive]) hr.le)))

omit [Finite X] [Nonempty X] [Fintype J] in
theorem shade_edge (C : Plot S T Δ) (hn : 0 < N) {b : Δ}
    (ht : P.start d ≤ step P e i.castSucc)
    (he : P.start e - i.val = P.start b - j.val)
    {r} (hr : 0 < r) :
    C.shade d r ≤ (C.lead b).f.high j.succ r + C.demand e b i j / r := by
  have hd : (C.lead b).f.edge j.succ - C.W ≤ C.demand e b i j := by
    change (flow S C.W C.F T b).edge _ - _ ≤ _
    unfold demand pressure
    dsimp only
    split
    · next h =>
      obtain ⟨e',rfl⟩ := Prod.mk.inj h
      rw [e']
      exact sub_le_self _ C.hw
    split
    · exact (sub_le_self _ C.hw).trans ((le_max_right ..).trans
        (le_add_of_nonneg_right (by linarith [C.positive])))
    exact sub_le_sub (le_max_right ..) le_rfl
  have hq : (C.lead b).f.rank j.castSucc ≤ C.U := C.net.rank b _
  have h : P.start d ≤ step P b j.castSucc := ht.trans_eq he
  refine (C.shadow hn h hr).trans (max_le (add_nonneg (Flight.high_nonneg ..)
    (div_nonneg (C.pos ..).le hr.le)) ?_)
  have he' := div_le_div_of_nonneg_right
    (show (C.lead b).f.edge j.succ + (C.lead b).f.rank j.castSucc ≤
      C.demand e b i j + 2*C.U by linarith only [hd,hq,C.reserve]) hr.le
  rw [add_div,add_div] at he'
  linarith only [he',(C.lead b).f.high_start j r]

#print axioms shade_edge
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
