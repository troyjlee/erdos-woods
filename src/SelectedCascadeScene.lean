import SelectedCascadeSpot
import SelectedCascadeCarrier
import SelectedCascadeBench

/-! The sensor cost of a first state with triangular recoding. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)
open Ledger Profile

variable {v : FinPlace K} {T : ℝ} {B : P.Schedule v 0}

abbrev Port (n : ℕ) := Option (Var (P.Assign n) P.Term)

structure Score (P : Mux K A J D N) (F : Type) [Field F] where
  U (n : ℕ) : Pulse (Port P n) F (P.Assign n) D
  w (n : ℕ) : Port P n → ℝ

variable {P}
structure Chart (Z : Zoom S) (B : P.Schedule v 0) (T : ℝ) where
  ok : B.OK T
  z : Z.I → ∀ i, P.Term i → S.B
  av (k i t) : (S.lab (Z.cold v k)).av (z k i t) =
      Real.exp (-(P.score B.h T B.δ B.β i t / Z.b k))

variable {Z}

def Chart.run (M : Chart Z B T) : B.Run T (Z.coldLab v) where
  ok := M.ok
  live := true
  b j := Z.b j
  scale := ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  F := F
  e := e
  σ := S.arena.emb
  emb := rfl
  z := M.z
  av := M.av

namespace Score

variable (G : Score P F)

def stake (Z : Zoom S) (T : ℝ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun m =>
    S.coldPrice ((G.U (Z.b m)).trial (P.rig e 1 T true (Z.b m))) (G.w (Z.b m))

def Funds (Z : Zoom S) (B : P.Schedule v 0) (T : ℝ) : Prop :=
  ∃ (Δ : Finset D) (C : Plot B T Δ) (M : Chart Z B T) (Y : C.Rack M.run)
    (Q : Y.Outlet), 0 < C.W ∧
      ∀ m d x, (G.U (Z.b m)).read S.arena (G.w (Z.b m)) d x =
        M.run.gauge d m * Q.x d m x

variable [Bose] [Profiles] [Costs]

theorem quote (hS : S.Valid) (hf : G.Funds Z B T) (hb : B.h = 1)
    (hn : 0 < N) {ε : ℝ} (he : settled B T ε) :
    G.stake Z T - bench Z P v T - const Z.U (P.cost (Z.coldLab v) B.δ -
      P.correction v 0 B.β) ≤ const Z.U ε := by
  obtain ⟨Δ,C,M,Y,Q,hw,hQ⟩ := hf
  have hh : G.stake Z T = (Q.output hw).rate := by
    unfold stake
    refine (mk_eq.mpr (Z.loss_cold hS v (fun n => (G.U n).trial
      (P.rig e 1 T true n)) G.w)).trans ?_

    apply mk_congr
    refine .of_forall fun m => ?_
    have hp := Q.price hw S.arena (G.w (Z.b m)) (G.U (Z.b m)) (hQ m)
    change ((G.U (Z.b m)).trial (P.rig e B.h T true (Z.b m))).price S.arena
        (S.lab (Z.cold v m)) (G.w (Z.b m)) = _ at hp
    rw [hb] at hp
    exact hp
  rw [hh]
  have hc := Q.bound hw hn rfl he
  rw [hb] at hc
  exact hc

#print axioms quote
end Score
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
