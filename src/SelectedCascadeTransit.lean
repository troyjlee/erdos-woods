import SelectedCascadeFunnel
/-! The cost of a single edge is sufficient unless its endpoints tie. -/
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


namespace Plot

variable (C : Plot S T Δ)

def debit (e : Hop Δ N) := C.amount (dst e) - C.W

omit [Fintype J] in
theorem debit_pos (e : Hop Δ N) : 0 ≤ C.debit e := by
  rw [debit,amount_dst]
  have h : 2*C.U+1 ≤ (C.lead e.1).f.edge e.2.succ := C.net.long _ _
  linarith only [h,C.reserve,C.positive]

omit [Fintype J] in
theorem bid (e f : Hop Δ N) :
    C.demand e.1 f.1 e.2 f.2 ≤ max (C.amount (dst e)) (C.amount (dst f)) + 2*C.U := by
  rw [amount_dst,amount_dst,demand,pressure]
  split
  · exact (le_max_left ..).trans (le_add_of_nonneg_right (by linarith [C.positive]))
  split
  · exact le_rfl
  exact le_trans (sub_le_self _ C.hw) (le_add_of_nonneg_right (by linarith [C.positive]))

omit [Fintype J] in
theorem upper (e f : Hop Δ N) (h : (P.band e.1 e.2).hi ≠ (P.band f.1 f.2).hi) :
    C.demand e.1 f.1 e.2 f.2 =
      max (C.amount (dst e)) (C.amount (dst f)) - C.W := by
  have hn : ((e.1 : D),e.2) ≠ ((f.1 : D),f.2) := fun he => h (by rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2])
  rw [amount_dst,amount_dst,demand,pressure]
  simp only [hn,h,↓reduceIte]
  rfl

omit [Fintype J] in
theorem relay (e f : Hop Δ N) :
    C.demand e.1 f.1 e.2 f.2 ≤ C.debit e + C.amount (dst f) + 4*C.U := by
  apply le_trans (C.bid e f)
  rw [debit,amount_dst,amount_dst]
  have hl (k : Hop Δ N) : 2*C.U+1 ≤ (C.lead k.1).f.edge k.2.succ := C.net.long _ _
  rcases le_total ((C.lead e.1).f.edge e.2.succ) ((C.lead f.1).f.edge f.2.succ) with h|h
  · rw [max_eq_right h]
    linarith only [C.reserve,C.debit_pos e,C.positive,hl e]
  rw [max_eq_left h]
  linarith only [C.reserve,C.positive,hl f]

omit [Fintype J] in
theorem transfer {e f k : Hop Δ N}
    (he : e = k ∨ (P.band e.1 e.2).hi < (P.band k.1 k.2).hi)
    (hf : f = k ∨ (P.band f.1 f.2).hi < (P.band k.1 k.2).hi)
    (h : ¬ (e = k ∧ f = k)) (hw : C.Wide) :
    C.demand e.1 f.1 e.2 f.2 ≤ C.debit k := by
  have strict {i : Hop Δ N} (hi : (P.band i.1 i.2).hi < (P.band k.1 k.2).hi) :
      C.amount (dst i) + 10*C.U ≤ C.amount (dst k) := by
    rw [amount_dst,amount_dst]
    exact hw.rising _ _ _ _ hi
  have weak {i : Hop Δ N} (hi : i = k ∨ (P.band i.1 i.2).hi < (P.band k.1 k.2).hi) :
      C.amount (dst i) ≤ C.amount (dst k) := by
    rcases hi with rfl|hh
    · exact le_rfl
    linarith only [strict hh,C.positive]
  by_cases eq : (P.band e.1 e.2).hi = (P.band f.1 f.2).hi
  · have hk : (P.band e.1 e.2).hi < (P.band k.1 k.2).hi := by
      rcases he with he|he
      · rw [eq]
        exact hf.resolve_left (fun hf => h ⟨he,hf⟩)
      exact he
    have hf' := strict (i:=f) (eq ▸ hk)
    rw [debit]
    have hm := max_le (le_sub_iff_add_le.mpr (strict hk)) (le_sub_iff_add_le.mpr hf')
    linarith only [hm,C.bid e f,C.reserve,C.positive]
  rw [C.upper e f eq,debit]
  exact sub_le_sub (max_le (weak he) (weak hf)) le_rfl

#print axioms transfer
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
