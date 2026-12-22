import OrdersConduct

/-!
# Linear tests on an ensemble of outputs

The number of packets and the number of linear functionals are
independent parameters. The latter does not enter the restoration cost.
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

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
variable {r : s.Leaf → 𝓞 K} {x y : Raw K b A q} {labels : s.Leaf → Finset Gal(K/ℚ)}
  {j : s.Leaf} {i : b}

namespace Output
variable {α : Type} [Fintype α] {m : ℕ} {a : 𝓞 K} {C Y : α → Circuit K b A q}

/-- A single linear functional on all coordinates of all packets,
with the modulus and requested depth stored in the same record. -/
structure Request (K β : Type) [Field K] where
  read : (β → 𝓞 K) →ₗ[𝓞 K] 𝓞 K
  level : ℝ
  m : ℕ

def values (C : α → Circuit K b A q) (z : X) (i : α × b) := (C i.1).out i.2 z

omit [NumberField K] [Fintype α] [Fintype b] [Finite X] [Nonempty X] in
theorem typed (C : α → Circuit K b A q) : A.Typed I (values C) :=
  fun _ _ h => funext fun i => (C i.1).typed i.2 h

def ask (C : α → Circuit K b A q) (l : Request K (α × b)) : Test K A :=
  Test.tap ⟨.full I,l.read ∘ values C,(typed C).post l.read,l.m⟩ l.level

theorem restore {l : Request K (α × b)}
    (h : Permits a l.m) (hl : l.level ≤ u)
    (hw : W.Sees (T.read L) w) (ht : ask Y l ≤ T)
    (hd : ∀ j i, W.At (up u)
      (fun k p => (Y j).out i (w k p) - a * (C j).out i (w k p))) :
    W.Sees ((ask C l).read L) w := by
  apply transmit (c:=.full I) h ((typed C).post l.read) ((typed Y).post l.read) hw ht _ hl
  have hs : W.At (up u) (fun k p => values Y (w k p) - a • values C (w k p)) :=
    World.at_pi.mpr fun i => hd i.1 i.2
  convert hs.map (fun _ => l.read) using 1
  funext k p
  simp only [Function.comp_apply,map_sub,map_smul,smul_eq_mul]

variable {μ : Type} [Fintype μ] {Z : μ → Request K (α × b)}

def requests (C : α → Circuit K b A q) (Z : μ → Request K (α × b)) :=
  ∑ l, ask C (Z l)

theorem all_requests
    (h : ∀ i, Permits a (Z i).m) (hl : ∀ i, (Z i).level ≤ u)
    (ht : requests Y Z ≤ T)
    (hd : ∀ {W : World L.series} {w : Signal W X}, W.Sees (T.read L) w →
       ∀ j i, W.At (up u) (fun k p => (Y j).out i (w k p) - a * (C j).out i (w k p))) :
    (requests C Z).read L ≤ T.read L := by
  rw [requests,Test.read_sum]
  refine Finset.sup_le fun i _ => Read.le_iff.mpr fun _ _ hw =>
    restore (h i) (hl i) hw (le_trans ?_ ht) (hd hw)
  exact Finset.single_le_sum (f:=fun i => ask Y (Z i))
    (fun _ _ => zero_le) (Finset.mem_univ i)

#print axioms all_requests
end Output
end ErdosWoods.Comparison.Orders.Tree
