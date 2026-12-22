import SelectedCascadeCommission
/-! Cumulative logarithmic radii for the marked channels and unchanged ordinary discounts. -/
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


variable [Finite X] (κ α : ℝ) (σ : K →+* ℂ) (r : Point Δ N → ℝ)

def rays (P : Mux K A J D N) (α : ℝ) (σ : K →+* ℂ) (r : Point Δ N → ℝ)
    (d : D) (t : P.Term d) :=
  if h : d ∈ Δ then r (⟨d,h⟩,t.1) else α + P.radius σ d t

def pathCost (P : Mux K A J D N) (κ α : ℝ) (σ : K →+* ℂ) (r : Point Δ N → ℝ)
    (d : D) (j : Fin (N+1)) :=
  if h : d ∈ Δ then κ * ∑ i ∈ Iic j, r (⟨d,h⟩,i) else P.beta κ α σ d j

omit [Fintype D] in
theorem stepCost {d : D} (hd : d ∈ Δ) (j) :
    diff (pathCost P κ α σ r d) j = κ * r (⟨d,hd⟩,j) := by
  cases j using Fin.cases with
  | zero =>
    have hm : Iic (0 : Fin (N+1)) = {0} := by ext i; simp
    simp [pathCost,hd,hm]
  | succ j =>
    have hm : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext i; simp only [mem_Iic,mem_insert,Fin.le_def,Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
      omega
    simp [pathCost,hd,hm,mul_add]

omit [Fintype D] in
theorem rank_eq (v : FinPlace K) (T : ℝ) (hd : Dedicated P Δ) :
    rank (book P v κ (pathCost P κ α σ r)) Δ T =
      Beam.Links.score (armed Δ) (P.score 1 T 0 0) + κ • rays P α σ r := by
  funext d t
  rw [rank,book]
  simp only [Beam.Links.score,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : d ∈ Δ
  · simp only [armed,h,decide_true,ite_true,rays,dite_true]
    have h₁ := stepCost (P:=P) κ α σ r h t.1
    have h₂ : P.discount κ d = 0 := by simp [Mux.discount,hd.delta ⟨d,h⟩]
    rw [←h₁]
    cases t.1 using Fin.cases with
    | zero => simp [Mux.score,h₂,add_assoc]
    | succ j => simp [Mux.score,h₂]; ring
  simp only [armed,h,decide_false,rays,dite_false]
  have hs := congrFun (congrFun (P.shift 1 T κ α σ) d) t
  simpa [PowerPrice.shift,Mux.score,pathCost,h] using hs.symm

#print axioms rank_eq
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
