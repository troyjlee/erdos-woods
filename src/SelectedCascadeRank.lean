import SelectedCascadePath
/-! A single finite rank on columns clears all allowable bounded losses
    in the direction of decreasing upper endpoints.  Ties need no rank loss. -/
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
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ} {T : ℝ}
  {Δ : Finset D} {W F : ℝ}


def step (P : Mux K A J D N) (d : D) (i : Fin (N+1)) := P.start d - i.val

omit [NumberField K] in
theorem step_pos (d : D) (i : Fin (N+1)) : 0 < step P d i :=
  sub_pos.mpr ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans_lt (P.start_gt d))

variable [Fintype D]

def bigger (P : Mux K A J D N) (x : ℝ) :=
  (univ : Finset (D × Fin N)).filter fun a => x < (P.band a.1 a.2).hi

def weight (P : Mux K A J D N) (W : ℝ) (d : D) (i : Fin (N+1)) :=
  (W+1) * (1 + (bigger P (bandAt (P.base d) i.val).hi).card)

omit [NumberField K] in
theorem spare (hW : 0 ≤ W) (d : D) (i : Fin (N+1)) :
    W < weight P W d i := by
  unfold weight
  rw [mul_add,mul_one]
  exact (lt_add_one W).trans_le (le_add_of_nonneg_right (by positivity))

omit [NumberField K] in
theorem less {d e : D} {i k : Fin N} (hW : 0 ≤ W)
    (h : (P.band d i).hi < (P.band e k).hi) :
    weight P W e k.castSucc + W ≤ weight P W d i.castSucc := by
  have hs : bigger P (P.band e k).hi ⊂ bigger P (P.band d i).hi := by
    constructor
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp ha).2⟩
    · intro hs
      exact (lt_irrefl _) (mem_filter.mp (hs (show (e,k) ∈ bigger P (P.band d i).hi
        from mem_filter.mpr ⟨mem_univ _,h⟩))).2
  have he : ((bigger P (P.band e k).hi).card : ℝ) + 1 ≤
      (bigger P (P.band d i).hi).card := by exact_mod_cast card_lt_card hs
  have hw := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ W+1)
  unfold weight
  simp only [Mux.band] at hw
  simp only [Fin.val_castSucc]
  linarith

def flow (S : P.Schedule v κ) (W F T : ℝ) (d : D) :=
  active S d (weight P W d) T F

variable (S : P.Schedule v κ) (W F T : ℝ) (d : D)

theorem level (i) :
    (flow S W F T d).level i = step P d i * (S.h*T) - F := rfl

theorem next (i : Fin N) :
    (flow S W F T d).level i.succ = (flow S W F T d).level i.castSucc - S.h*T := by
  simp only [level,step,Fin.val_succ,Fin.val_castSucc]
  push_cast
  ring

theorem flowEdge (i : Fin N) :
    (flow S W F T d).edge i.succ =
      (P.band d i).hi * (S.h*T) + S.γ d i.succ - S.γ d i.castSucc :=
  Tilt.edge_eq ..

#print axioms less
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
