import Three.Bridge.Grid

/-!
# The ten independent integral parameters in equation (4)

Use indices 0 through 5 for the six block variables and 6 through 9
for s, y, T and V. Evaluation commutes with this graph over every
commutative ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Blocks (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


variable {R S : Type} [CommRing R] [CommRing S] {w : Slot → ℕ}

def assemble (w : Slot → ℕ) (x : Slot → R) (s y T V : R) : Axis → R
  | .x i => x i
  | .s => s
  | .y => y
  | .T => T
  | .V => V
  | .r => y^3 - y*s^110 - Blocks.monomial w x
  | .W => Blocks.monomial (fun i => w i - 1) x
  | .v => s*T + Blocks.monomial (fun i => w i - 1) x * V - 1

theorem assemble_map (f : R →+* S) (w : Slot → ℕ) (x : Slot → R) (s y T V : R)
    (i : Axis) :
    f (assemble w x s y T V i) = assemble w (f ∘ x) (f s) (f y) (f T) (f V) i := by
  cases i <;> simp [assemble,Blocks.monomial,map_prod]

def graph (w : Slot → ℕ) : Integral :=
  assemble w (fun i => X (Fin.castAdd 4 i)) (X 6) (X 7) (X 8) (X 9)

theorem identify_graph (w : Slot → ℕ) (u : Params) :
    identify (graph w) u =
      assemble w (fun i => u (Fin.castAdd 4 i)) (u 6) (u 7) (u 8) (u 9) := by
  funext i
  simp only [identify,graph,assemble_map,Function.comp_def,eval_X]

theorem graph_surj (w : Slot → ℕ) (x : Slot → ℤ) (s y T V : ℤ) :
    ∃ u : Params, identify (graph w) u = assemble w x s y T V := by
  let v : Fin 4 → ℤ := ![s,y,T,V]
  let u : Params := Fin.append x v
  have hu : (fun i : Slot => u (Fin.castAdd 4 i)) = x :=
    funext (Fin.append_left x v)
  refine ⟨u,?_⟩
  rw [identify_graph,hu]
  rfl

theorem monomial_degree (w : Slot → ℕ) (h : ∑ i, w i ≤ 35) :
    (Blocks.monomial w (fun i : Slot => (X (Fin.castAdd 4 i):MvPolynomial (Fin 10) ℤ))).totalDegree
      ≤ 35 := by
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ h)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [totalDegree_X,mul_one] using
    totalDegree_pow (X (Fin.castAdd 4 i) : MvPolynomial (Fin 10) ℤ) (w i)

theorem graph_degree (h : ∑ i, w i ≤ 35) (i : Axis) : (graph w i).totalDegree ≤ 111 := by
  have bt := monomial_degree w h
  have dt := monomial_degree (fun i => w i-1)
    ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => Nat.sub_le (w i) 1).trans h)
  cases i <;> simp only [graph,assemble,totalDegree_X] <;> try decide
  · refine (totalDegree_sub _ _).trans (max_le ?_ (bt.trans (by decide)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans ?_)
      ((totalDegree_mul _ _).trans ?_))
    · simp
    rw [totalDegree_X]
    have t := totalDegree_pow (X 6 : MvPolynomial (Fin 10) ℤ) 110
    rw [totalDegree_X] at t
    omega
  · exact dt.trans (by decide)
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
    ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_X]
  omega

open ErdosWoods.Three.Witt

variable [CharP K p]

theorem frob_int (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (z : ℤ) :
    (z:K)^p = z := by rw [← frobenius_def,map_intCast]

theorem on_graph (w : Slot → ℕ) (u : Params) :
    OnGraph w (lift p K (identify (graph w) u)) := by
  rw [identify_graph]
  constructor
  · simp [eqMain,Witt.norm,Q,lift,assemble,Blocks.monomial,Int.cast_prod]
  · simp only [eqRepeat,repeatPart,lift,assemble,Blocks.monomial,map_intCast]
    rw [← frobenius_def p,map_prod]
    simp only [map_pow,map_intCast,Int.cast_prod,Int.cast_pow,sub_self]
  simp only [eqUnit,lift,assemble,map_intCast,frob_int]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one,sub_self]

theorem on_nodes (w : Slot → ℕ) (j : Box) : OnGraph w (nodes p K (graph w) j) :=
  on_graph w (sample j)

#print axioms on_nodes
#print axioms graph_degree
end ErdosWoods.Three.Bridge
