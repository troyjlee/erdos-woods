import SelectedCascadeMount
/-! The recoded empirical test has the asserted cold zoom price. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ} {B : P.Schedule v 0}
  {T c : ℝ} [Fintype D]
open Beam.Links

variable [Fintype J] [Finite X] {S : Gauss.System e} (Z : Zoom S)
  (H : Door B Δ T c)
namespace Door


variable [Algebra.IsAlgebraic ℚ F] (A₀ : Bank P Δ v) (u : Gal(K/ℚ))

def ticket (B : P.Schedule v 0) (T c : ℝ) : Score P F where
  w n := first B Δ T c n
  U n := A₀.pulse e u n

open Tape

include H in
theorem funded :
    (ticket (e:=e) A₀ u B T c).Funds Z B T := by
  let R := (chart Z H).run
  let I := mount Z H A₀ u
  let η : Scalars (Z.coldLab v) := fun m => ↑(A₀.factor e u (Z.b m))
  have hη : Tiny (Z.coldLab v) η 0 := by
    intro m
    rw [zero_div,neg_zero,exp_zero]
    exact ((Z.coldLab v).lab m).toPriceAt.ultra.apply_natCast_le_one
      (map_zero_le _ 1) (map_one _)
  let b : D → Batch R := fun d m x =>
    (A₀.pulse e u (Z.b m)).read S.arena (first B Δ T c (Z.b m)) d x
  obtain ⟨Q,hQ⟩ := I.outlet (charged Z H) η hη b (by
    intro d
    funext m x
    refine (A₀.read e u S.arena _ d x).trans ?_
    exact congrArg ((A₀.factor e u (Z.b m) : S.B) * ·)
      (reflect Z H A₀ u m x d).symm)
    (by
      intro d hd
      funext m x
      refine (A₀.omit_read e u S.arena _ d hd x).trans ?_
      unfold Bank.idle
      unfold Mux.Schedule.Run.sensed Rig.signal
      refine sum_congr rfl fun t _ => ?_
      simp only [Chart.run,chart,forward,armed,hd,decide_false]
      rfl)
  refine ⟨Δ,H.C,chart Z H,I.rack (charged Z H),Q,?_,hQ⟩
  rw [H.eq]
  exact add_pos_of_nonneg_of_pos H.pos one_pos

#print axioms funded
end Door
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
