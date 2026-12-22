import SelectedArchiveTurn

/-! # Rotating raw signals without changing the earlier markers -/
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
variable (σ : Gal(K/ℚ)) (z : Raw K b A q)

def rotate : Raw K b A q where
  val j k := σ⁻¹ • z.val j k
  typed j k := (z.typed j k).post (σ⁻¹ • ·)

omit [Finite X] [Nonempty X] in
theorem line_rotate (j : s.Leaf) (g : Gal(K/ℚ)) :
    (z.rotate σ).line j g D t = z.line j (σ*g) D t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : ((fun r : 𝓞 K => g⁻¹ • r) ∘ (z.rotate σ).val j i) =
      (fun r : 𝓞 K => (σ*g)⁻¹ • r) ∘ z.val j i := by
    funext x
    simp [rotate,mul_smul]
  simp [Jet.leaf,ht]

variable {z} {C : Circuit K b A q} {E : s.Leaf → b → b → 𝓞 K} {B : Finset s.Leaf}
/-- Receive all jet orders up to the number of distinct marked leaves.
The bands may be larger than the paths used in this proof. -/
theorem Uses.turned (hz : z.Uses E C) (h : Pitch η) (hk : 0 < κ)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hb : C.background t ≤ S)
    (hm : ∀ i ∈ B, ∃ F : Band, h.path D (s.depth i) ≤ F ∧ (z.rotate σ).line i τ F t ≤ S)
    {n : ℕ} (hn : n ≤ B.card) (k : b) :
    σ⁻¹ • C.out k ∈ deliveries S I κ τ D n u := by
  obtain ⟨B',hs,he⟩ := Finset.exists_subset_card_eq hn
  have hj : n = ∑ i : s.Leaf, if i ∈ B' then 1 else 0 := by simp [he]
  rw [hj]
  apply Circuit.Turn.sum_delivery σ⁻¹ h C hk hb hu ht
  intro i j
  by_cases hi : i ∈ B'
  · rw [ite_eq_left hi,hz i j,inputs,Finset.smul_sum]
    apply Submodule.sum_mem
    intro r _
    rw [show σ⁻¹ • (E i j r • z.val i r) =
      (σ⁻¹ • E i j r) • (z.rotate σ).val i r by
        funext x; simp [rotate,smul_mul']]
    apply Submodule.smul_mem
    obtain ⟨F,hF,hS⟩ := hm i (hs hi)
    obtain ⟨R,rfl⟩ := exists_add_of_le ((one_le i r).trans hS)
    exact delivery_left (delivery_le hF le_rfl (delivery_leaf ((z.rotate σ).typed i r)))
  · rw [ite_eq_right hi]
    exact zero_delivery (Circuit.Turn.tapped σ⁻¹ (Circuit.record_read (tf:=C.terminal_typed i) ((C.record_le i).trans hb) j))

#print axioms Uses.turned
end Raw
end ErdosWoods.Comparison.Orders.Tree
