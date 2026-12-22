import OrdersC1

/-!
# Matrix-transformed inputs with raw conjugate markers

The test has its windows on untransformed leaf vectors. The arbitrary
integral matrices between these vectors and the input to the convolution
tree need not commute with conjugation or admit integral inverses.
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

/-- Raw vectors before the integral change of basis in each leaf. -/
structure Raw (K b : Type) [Field K] (A : Env X) {η : ℝ} {s : Shape} {I : Sector}
    (q : Direction η s I) where
  val (j : s.Leaf) (i : b) : X → 𝓞 K
  typed (j : s.Leaf) (i : b) : A.Typed (q.sector j) (val j i)

namespace Raw
variable {z : Raw K b A q} {C : Circuit K b A q}
  {E : s.Leaf → b → b → 𝓞 K} {B : Finset s.Leaf}

def line (z : Raw K b A q) (i : s.Leaf) (τ : Gal(K/ℚ)) (D : Band) (t : ℝ) : Test K A :=
  ∑ k, Jet.leaf τ (z.typed i k) D t

def inputs (z : Raw K b A q) (E : s.Leaf → b → b → 𝓞 K) (j : s.Leaf) (i : b) : X → 𝓞 K :=
  ∑ r, E j i r • z.val j r

omit [Finite X] [Nonempty X] [NumberField K] in
theorem typed_inputs (j : s.Leaf) (i : b) :
    A.Typed (q.sector j) (z.inputs E j i) := by
  intro x y h
  simp only [inputs,Finset.sum_apply,Pi.smul_apply,z.typed j _ h]

def Uses (z : Raw K b A q) (E : s.Leaf → b → b → 𝓞 K) (C : Circuit K b A q) :=
  ∀ j k, C.terminal j k = z.inputs E j k

omit [Finite X] [Nonempty X] in
theorem one_le (i : s.Leaf) (k : b) :
    Jet.leaf τ (z.typed i k) D t ≤ z.line i τ D t :=
  Finset.single_le_sum (f:=fun k => Jet.leaf τ (z.typed i k) D t)
    (fun _ _ => zero_le) (Finset.mem_univ k)

/-- Receive all jet orders up to the number of distinct marked leaves.
The bands may be larger than the paths used in this proof. -/
theorem Uses.orders (hz : z.Uses E C) (h : Pitch η) (hk : 0 < κ)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hb : C.background t ≤ S)
    (hm : ∀ i ∈ B, ∃ F : Band, h.path D (s.depth i) ≤ F ∧ z.line i τ F t ≤ S)
    {n : ℕ} (hn : n ≤ B.card) (k : b) :
    C.out k ∈ deliveries S I κ τ D n u := by
  obtain ⟨B',hs,he⟩ := Finset.exists_subset_card_eq hn
  have hj : n = ∑ i : s.Leaf, if i ∈ B' then 1 else 0 := by simp [he]
  rw [hj]
  apply C.sum_delivery h hk hb hu ht
  intro i j
  by_cases hi : i ∈ B'
  · rw [ite_eq_left hi,hz i j,inputs]
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    obtain ⟨F,hF,hS⟩ := hm i (hs hi)
    obtain ⟨R,rfl⟩ := exists_add_of_le ((one_le i r).trans hS)
    exact delivery_left (delivery_le hF le_rfl (delivery_leaf (z.typed i r)))
  · rw [ite_eq_right hi]
    exact zero_delivery (Circuit.record_read (tf:=C.terminal_typed i) ((C.record_le i).trans hb) j)

#print axioms Uses.orders
end Raw
end ErdosWoods.Comparison.Orders.Tree
