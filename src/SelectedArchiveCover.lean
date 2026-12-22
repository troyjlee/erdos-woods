import SelectedArchiveLedger

/-! # Reduced readings of a fixed batch -/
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

namespace Archive
open Finset

lemma front_bound [L.WindowLaws] (C : Circuit K b A q) (ℓ : ℕ) [NeZero ℓ] (hu : 0 ≤ u) :
    ((C.frontTap ℓ u).read L).UB ⊥ (Asymptotic.const L.U (u*Circuit.headRate I K b ℓ)) := by
  have h := Raw.front_price L C ℓ hu
  rw [Circuit.bothTaps,Test.read_add,Circuit.literal_read] at h
  simpa using h

end Archive

namespace PacketBatch
open Finset Archive
variable {χ Ω : Type} [Fintype Ω] (H : PacketBatch K b q χ Ω) (Y : PanelTime K s χ)

def terminal (t : ℝ) : Test K H.env := marks H.rawSignal (H.marksAt Y) t

def prefixBill (ℓ : ℕ) (u : ℝ) : Test K H.env := ∑ i, (H.circuits i).frontTap ℓ u

lemma reduced (ℓ : ℕ) (a : ℝ) :
    (H.prior Y ℓ).scale a = H.terminal Y (a * Y.markerDepth) +
      H.prefixBill ℓ (a * Y.prefixDepth) + (H.fixed Y).scale a := by
  rw [H.prior_eq]
  simp only [terminal,prefixBill,marks,Raw.line,Jet.leaf,Test.win,map_add,map_sum,Test.scale_run,
    Circuit.frontTap,Test.tap]

def markersFace (t : ℝ) := budget q b (H.marksAt Y) t

def frontFace (_H : PacketBatch K b q χ Ω) (ℓ : ℕ) (u : ℝ) := Fintype.card Ω * (u * Circuit.headRate I K b ℓ)

def total (ℓ : ℕ) := H.markersFace Y Y.markerDepth + H.frontFace ℓ Y.prefixDepth

lemma total_mul (ℓ : ℕ) (a : ℝ) :
    a * H.total Y ℓ =
      H.markersFace Y (a * Y.markerDepth) + H.frontFace ℓ (a * Y.prefixDepth) := by
  rw [total,markersFace,markersFace,budget,budget,mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => by ring) (by unfold frontFace;ring)

variable [L.WindowLaws]

theorem all_front (ℓ : ℕ) [NeZero ℓ] (hu : 0 ≤ u) :
    ((H.prefixBill ℓ u).read L).UB ⊥ (Asymptotic.const L.U (H.frontFace ℓ u)) := by
  rw [prefixBill,frontFace,Test.read_sum,←Finset.card_univ,←nsmul_eq_mul,
    ←sum_const,map_sum]
  refine (Read.ub_finset_sup (S:=fun _ => ⊥) (fun i _ => front_bound (H.circuits i) ℓ hu)).mono
    le_rfl (Finset.sup_le fun _ _ => le_rfl)

def BasisTest (a : ℝ) := H.terminal Y (a * Y.markerDepth) + (H.fixed Y).scale a

theorem bill {ℓ : ℕ} {a g f : ℝ}
    (hw : ((H.terminal Y (a * Y.markerDepth)).read L).UB ⊥
      (Asymptotic.const L.U (H.markersFace Y (a * Y.markerDepth) - g)))
    (hf : ((H.prefixBill ℓ (a * Y.prefixDepth)).read L).UB ((H.BasisTest Y a).read L)
      (Asymptotic.const L.U (H.frontFace ℓ (a * Y.prefixDepth)-f))) :
    L.testPrice.cost ((H.prior Y ℓ).scale a) ≤
      a * H.total Y ℓ - (g+f) + L.testPrice.cost ((H.fixed Y).scale a) := by
  rw [← Asymptotic.const_le (u:=L.U),total_mul]
  simp only [map_add,map_sub,L.const_testPrice]
  rw [H.reduced,add_right_comm,Test.read_add]
  have hg := hw.sup_right (((H.fixed Y).scale a).read L)
  rw [bot_sup_eq] at hg
  rw [BasisTest,Test.read_add] at hf
  rw [Test.read_add]
  have he := (hf.sup_left ((H.BasisTest Y a).read L)).cost
  rw [BasisTest,Test.read_add,sup_idem] at he
  refine he.trans ?_
  rw [map_sub]
  have hg' := hg.cost
  rw [map_sub] at hg'
  exact (add_le_add_left hg' _).trans_eq (by abel)

#print axioms bill
end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
