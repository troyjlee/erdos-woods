import SelectedCascadeAggregate
/-! The exact reserve of one marked channel after the geometric average. -/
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

variable {K X D J : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} {P : Mux K A J D N} {Δ : Finset D}
  (σ : K →+* ℂ) (g : Sheet (board P Δ) N) {r κ : ℝ} (α : ℝ)


def massAt (P : Mux K A J D N) (d : D) (j : Fin (N+1)) :=
  P.weight d * ratio (P.base d) ^ j.val

def mainCost (d : Δ) (j : Fin N) :=
  vertex (massAt P d j.castSucc) (massAt P d j.succ)
    (g.L (d,j.castSucc) (d,j.castSucc)) (g.U (d,j.castSucc) (d,j.castSucc))

def tailCost (d : Δ) :=
  fuel (massAt P d (Fin.last N)) - massAt P d (Fin.last N) * log (g.L (tip d) (tip d))

def loss (P : Mux K A J D N) (d : D) := ∑ j, massAt P d j

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem left_log (d : Δ) (hr : 0 < r) :
    Bank.radii g α r (d,0) = log r + log (g.L (d,0) (d,0)) -
      log (P.weight d) / 2 + α := by
  have hm := Bank.charge_pos P Δ α d
  simp only [Bank.radii,Sheet.radius,Fin.cases_zero]
  rw [log_div (mul_pos hr (g.lead_pos d)).ne' (sqrt_pos.mpr hm).ne',
    log_mul hr.ne' (g.lead_pos d).ne',log_sqrt hm.le,
    Bank.charge,log_mul (P.weight_pos _).ne' (exp_pos _).ne',log_exp]
  unfold Sheet.lead root
  ring

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem step_log (d : Δ) (j : Fin N) (hr : 0 < r) :
    Bank.radii g α r (d,j.succ) =
      log r + log (g.L (d,j.succ) (d,j.succ)) +
        log (g.U (d,j.castSucc) (d,j.castSucc)) := by
  simp only [Bank.radii,Sheet.radius,Fin.cases_succ]

  rw [log_mul hr.ne' (g.factor_pos _).ne',Sheet.factor,
    log_mul (g.posU _).ne' (g.posL _).ne']
  simp [src,dst,add_comm,add_assoc]

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem revenue (d : Δ) (hr : 0 < r) :
    (∑ j, massAt P d j * Bank.radii g α r (d,j)) =
      P.weight d * (α - eulerMascheroniConstant/2) + loss P d * log r -
        ((∑ j, mainCost g d j) + tailCost g d) := by
  have hf := fuel_sum (massAt P d) (fun j => g.L (d,j) (d,j))
    (fun j => g.U (d,j.castSucc) (d,j.castSucc))
  change (∑ j, mainCost g d j) + tailCost g d = _ at hf
  have hz : massAt P d 0 = P.weight d := by simp [massAt]
  rw [hf,loss,Fin.sum_univ_succ,Fin.sum_univ_succ (massAt P d),
    Fin.sum_univ_succ (fun i => massAt P d i * log (g.L (d,i) (d,i))),hz,left_log g α d hr]
  simp_rw [step_log g α d _ hr,mul_add,sum_add_distrib,←sum_mul]
  unfold fuel
  ring

#print axioms revenue
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
