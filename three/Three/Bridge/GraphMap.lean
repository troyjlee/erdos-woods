import Three.Bridge.FibreDegree

/-! # Interpolation nodes on the seven-parameter graph -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Compact (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


open Fibre

def graph (w : Slot → ℕ) : Integral := site w X

theorem identify_graph (w : Slot → ℕ) (u : Params) :
    identify (graph w) u = site w u := by
  funext i
  simp only [identify,graph,site_map,Function.comp_def,eval_X]

theorem graph_slices (k : Row) : Slices (graph (Compact.weight k)) := by
  intro i u
  refine ⟨site _ (slice u i),line_cost u i k,line_constant u i k,?_⟩
  intro t
  have eq : eval t ∘ slice u i = Function.update u i (t 0) := by
    ext j
    by_cases hj : j = i <;> simp [slice,hj]
  funext a
  rw [identify_graph,Fibre.site_map,eq]

open ErdosWoods.Three.Witt

variable [CharP K p]

theorem frob_int (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (z : ℤ) :
    (z:K)^p = z := by rw [← frobenius_def,map_intCast]

theorem on_graph (w : Slot → ℕ) (hw : w 0 = 1) (u : Params) :
    OnGraph w (lift p K (identify (graph w) u)) := by
  rw [identify_graph,site]
  constructor
  · simpa [eqMain,Witt.norm,Q,lift,assemble,Compact.monomial,Int.cast_prod]
      using congrArg (Int.cast : ℤ → WittVector p K) (vanishes w hw u).1
  · simp only [eqRepeat,repeatPart,lift,assemble,Compact.monomial,map_intCast]
    rw [← frobenius_def p,map_prod]
    simp only [map_pow,map_intCast,Int.cast_prod,Int.cast_pow,sub_self]
  simp only [eqUnit,lift,assemble,map_intCast,←pow_mul,Nat.mul_comm 6 p,pow_mul _ p 6,frob_int]
  simpa [Compact.monomial,Int.cast_prod] using congrArg (Int.cast : ℤ → K) (vanishes w hw u).2

theorem on_nodes (w : Slot → ℕ) (hw : w 0 = 1) (j : Box) : OnGraph w (nodes p K (graph w) j) :=
  on_graph w hw (sample j)

#print axioms on_nodes
#print axioms graph_slices
end ErdosWoods.Three.Bridge
