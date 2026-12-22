import SelectedArchiveCover

/-! # Upper bounds at the reduced marker and prefix depths -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Jets Real
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ σ : Gal(K/ℚ)} {D B : Band}
open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
  {j : s.Leaf} {i : b}

namespace PacketBatch
open Finset Archive Schedule
variable {χ Ω : Type} [Fintype Ω] (H : PacketBatch K b q χ Ω) (Y : PanelTime K s χ)

lemma terminal_cost (t : ℝ) :
    H.markersFace Y t =
      Fintype.card b * (I.mass*t*
        ((Book.join H.book).length Y.cells +
          Fintype.card (Book.join H.book).Index * (2*Y.slack))) := by
  simp only [markersFace,budget,marksAt,Book.family,q.same_mass,Cells.physical_len,
    Book.length,←Finset.mul_sum,←sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma total_eq (ℓ : ℕ) :
    H.total Y ℓ =
      H.capacity Y + Fintype.card b * I.mass * Y.markerDepth *
        Fintype.card (Book.join H.book).Index * (2*Y.slack) +
      Fintype.card Ω * (Y.prefixDepth * Circuit.headRate I K b ℓ) := by
  rw [total,H.terminal_cost,capacity,Book.capacity,frontFace]
  ring

lemma front_basic [L.WindowLaws] (a : ℝ) (ℓ : ℕ) [NeZero ℓ] (hu : 0 ≤ a * Y.prefixDepth) :
    ((H.prefixBill ℓ (a * Y.prefixDepth)).read L).UB ((H.BasisTest Y a).read L)
      (Asymptotic.const L.U (H.frontFace ℓ (a * Y.prefixDepth)-0)) := by
  rw [sub_zero]
  exact (H.all_front ℓ hu).mono le_rfl bot_le

variable [L.WindowLaws]

theorem at_face (a : ℝ) (ℓ : ℕ) [NeZero ℓ]
    (ht : 0 ≤ a * Y.markerDepth) (hu : 0 ≤ a * Y.prefixDepth) :
    L.testPrice.cost ((H.prior Y ℓ).scale a) ≤
      a * H.total Y ℓ + L.testPrice.cost ((H.fixed Y).scale a) := by
  have hw := (Archive.marks_windows (R:=H.rawSignal) (F:=H.marksAt Y)).afford (L:=L) ht
  rw [tariff_marks,← sub_zero (budget ..)] at hw
  simpa only [add_zero,sub_zero] using H.bill Y hw (H.front_basic Y a ℓ hu)

variable [IsGalois ℚ K] [Profiles]

theorem far_price (a : ℝ) (ℓ : ℕ) [NeZero ℓ]
    (ht : 0 ≤ a * Y.markerDepth) (hu : 0 ≤ a * Y.prefixDepth)
    (hk : 0 < κ) (hv : v.abv (discr K) = 1)
    {d : Finset (Book.join H.book).Index} {r : (Book.join H.book).Index → ℝ}
    (h : Arrived v κ (a * Y.markerDepth) H.rawSignal (H.marksAt Y) d r) :
    L.testPrice.cost ((H.prior Y ℓ).scale a) ≤
      a * H.total Y ℓ - I.mass * Fintype.card b * (∑ i ∈ d, r i)
       + L.testPrice.cost ((H.fixed Y).scale a) := by
  simpa only [add_zero] using H.bill Y (h.far (L:=L) hk hv ht) (H.front_basic Y a ℓ hu)

#print axioms far_price
end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
