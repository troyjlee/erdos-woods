import OrdersScalarCover
import OrdersScalarPad
import SelectedArchiveCharged

/-! # Per-leaf local savings after enlargement on both sides -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)

open Cone ProbeCalculus WindowPrice Jet.Scalar
variable {Q : Prism v.resPrime E} {b : Budget v.resPrime} {κ t : ℝ}
  {Z : ScaledModel v κ}
  {X : Type} [Fintype X] [Nonempty X] {M : Env X}
  {W : World Z.series} {I : Sector} {x : X → 𝓞 E} {S : Test E M}
  {T : Frame Z.series Q b}


variable {v A Y f}
open ErdosWoods.Comparison.Orders.Tree
namespace Active
variable {B : Shape} {η ε : ℝ} {m : Type} [Fintype m] {dir : Direction η B I}
  [Profiles] [Z.WindowLaws] (u : Board E A → ℕ) (l : B.Leaf)
  (hk : 0 < κ) (he : 0 ≤ ε)


theorem edge_cost (hx : M.Typed I x) (ht : 0 ≤ t)
    (sub : A.panelCuts v.resPrime ⊆ C) (ha : Available v Q)
    (hr : ReadyAt Y (enumerate v A (Function.curry u)) Q (B.share l*t) 0) :
    ((∑ i : Slots u, Jet.leaf (label u i)⁻¹ hx
      (Circuit.markerBand (i.val.2.val.scale κ hk) l he) t).read Z).UB ⊥
        (Asymptotic.const Z.U (I.mass *
          ((boardLength A (Function.curry u) + 2*ε*Fintype.card (Slots u))*t -
           Y.estimate (fun r => interaction Q (enumerate v A (Function.curry u) r))/B.share l))) := by
  obtain ⟨b,T,hT,h⟩ := scalar_frame hk Z ha ht Y (Function.curry u) (scale_pos l)
  let L := leafProbe v A T I Y (Function.curry u) (scale_pos l) t
  have hp := reading_price I hx L
  have hc : L.cap = _ := leaf_cost (scale_pos l) T I sub h hr
  rw [hc] at hp
  have hs (i : Slots u) := (fringe (L:=Z) (label u i)⁻¹ hx
    ((i.val.2.val.scale κ hk).scale _ (scale_pos l)) he ht).mono le_rfl
      (contains_leaf (scale_pos l) hk ht sub hT (f:=Function.curry u) h
        (label u i) i.val.2 i.property hx)
  have h₁ := Read.ub_finset_sup (d:=univ) fun i _ => hs i
  rw [Test.read_sum]
  refine ((h₁.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).trans hp).weaken ?_
  rw [←map_sum,←map_add,Asymptotic.const_le,sum_const,card_univ,nsmul_eq_mul]
  exact (by ring : _ = _).le


theorem line_cost (z : Raw E m M dir) (ht : 0 ≤ t)
    (sub : A.panelCuts v.resPrime ⊆ C) (ha : Available v Q)
    (hr : ReadyAt Y (enumerate v A (Function.curry u)) Q (B.share l*t) 0) :
    ((lines u l z hk he t).read Z).UB ⊥
        (Asymptotic.const Z.U (I.mass * Fintype.card m *
          ((boardLength A (Function.curry u) + 2*ε*Fintype.card (Slots u))*t -
           Y.estimate (fun r => interaction Q (enumerate v A (Function.curry u) r))/B.share l))) := by
  have h := Read.ub_finset_sup (d:=univ) fun k _ =>
    edge_cost (Z:=Z) u l hk he (z.typed l k) ht sub ha hr
  simp only [lines,Raw.line]
  rw [sum_comm, Test.read_sum]
  refine (h.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  rw [←map_sum,Asymptotic.const_le,sum_const,card_univ,nsmul_eq_mul,dir.same_mass]
  exact (by ring : _ = _).le

variable (U : B.Leaf → Board E A → ℕ)

def boardCredit (Q : Prism v.resPrime E) (Y : Division (base v.resPrime) C) :=
  ∑ j, Y.estimate (fun r => interaction Q (enumerate v A (Function.curry (U j)) r)) / B.share j

def Deep (Q : Prism v.resPrime E) (Y : Division (base v.resPrime) C) (t : ℝ) :=
  ∀ j, ReadyAt Y (enumerate v A (Function.curry (U j))) Q (B.share j*t) 0

theorem solo_cost (z : Raw E m M dir) (hu : ∀ l x, U l x ≤ 1) (ht : 0 ≤ t)
    (sub : A.panelCuts v.resPrime ⊆ C) (ha : Available v Q) (hr : Deep U Q Y t) :
    ((z.solo (tag U hk he) t).read Z).UB ⊥
        (Asymptotic.const Z.U (Archive.tariff t (z.solo (tag U hk he) t) -
          I.mass * Fintype.card m * boardCredit U Q Y)) := by
  have h := Read.ub_finset_sup (d:=univ) fun l _ =>
    line_cost (Z:=Z) (U l) l hk he z ht sub ha (hr l)
  have h₀ : Archive.tariff t (z.solo (tag U hk he) t) = budget dir m (tag U hk he) t :=
    Archive.tariff_marks
  rw [h₀,budget_eq U hk he hu,solo_eq,Test.read_sum]
  refine (h.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  rw [←map_sum,Asymptotic.const_le,←mul_sum,sum_sub_distrib,←sum_mul,boardCredit]
  exact (by ring : _ = _).le

#print axioms solo_cost
end Active
end ErdosWoods.Comparison.Orders.Radicals
