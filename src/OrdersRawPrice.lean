import OrdersPrefixDebit
import OrdersC4

/-!
# The leaf tap pays for all low-depth measurements

The number of values of a leaf bounds the price, regardless of the
shadow registers or any correlations between leaves. This upper
estimate also allows singular transformations on the leaves.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

namespace Raw
variable {z : Raw K b A q} {C : Circuit K b A q}
  {E : s.Leaf → b → b → 𝓞 K} {B : Finset s.Leaf}

open Real Filter Profile
variable {v : FinPlace K} {L : ScaledModel v κ} {W : World L.series} {w : Signal W X}
  {m : ℕ} {H d : ℝ}
  {μ : Type} [Fintype μ] {F : μ → Mark K Unit s}

def values (z : Raw K b A q) (j : s.Leaf) (x : X) (i : b) := z.val j i x

def all (z : Raw K b A q) (L : ScaledModel v κ) (u : ℝ) : Reading L.series A :=
  Finset.univ.sup fun j => Read.tap (up u) (fun _ => z.values j)

def leafPrice (z : Raw K b A q) : ℝ :=
  ∑ j, (q.sector j).mass * log (Set.range (z.values j)).ncard

omit [Fintype b] in
theorem all_upper (z : Raw K b A q) (L : ScaledModel v κ) (hu : 0 ≤ u) :
    (z.all L u).UB ⊥ (Asymptotic.const L.U (u*z.leafPrice)) := by
  have h (j : s.Leaf) : A.Typed (q.sector j) (z.values j) :=
    fun _ _ e => funext fun i => z.typed j i e
  have ha := Read.ub_finset_sup (d:=Finset.univ) fun j _ =>
    Shadow.price (c:=.full (q.sector j)) (L:=L.series) (h j) hu
  simp only [Finset.sup_bot,←map_sum] at ha
  refine ha.weaken (le_of_eq ?_)
  congr 1
  rw [leafPrice,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (q.sector i).mass * u * _ = _
  ring

theorem all_at (hw : W.Sees (z.all L u) w) (j : s.Leaf) (i : b) :
    W.At (up u) (fun a p => z.val j i (w a p)) :=
  World.at_pi.mp
    (World.sees_tap.mp ((World.sees_finset_sup.mp hw).2 j (Finset.mem_univ _))).2 i

theorem Uses.upper (hz : z.Uses E C) (hu : 0 ≤ u) (hh : u ≤ H)
    (hw : W.Sees ((C.background H).read L) w) (hx : W.Sees (z.all L u) w) :
    W.Sees ((C.literal u).read L) w := by
  refine C.upper hu hh hw (fun j i => ?_)
  convert World.at_sum (d:=Finset.univ) (fun k _ =>
    (all_at hx j k).map fun _ x => E j i k * x) using 1
  funext a p
  simp only [hz j i, inputs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms all_upper
#print axioms Uses.upper
end Raw
end ErdosWoods.Comparison.Orders.Tree
