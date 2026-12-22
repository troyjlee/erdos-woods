import OrdersScalarFold
import OrdersDelivery

/-! # Recovering the joint scalar profile from delivered shifted markers -/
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
  {X : Type} [Finite X] [Nonempty X] {M : Env X}
  {W : World Z.series} {I : Sector} {x : X → 𝓞 E} {S : Test E M}
  {T : Frame Z.series Q b}


variable {v A Y f}

theorem active_slot {B : Band}
    {i : Jets.Slot v.resPrime E}
    (hi : i ∈ enumerate v A f (sample B)) :
    ∃ g I m, m ∈ A.hits v.resPrime (sample B) I ∧ i = location v m g ∧
      (enumerate v A f (sample B)).count i = f g I := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hi
  obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp h
  have hm' := mem_toList.mp hm
  exact ⟨g,I,m,hm',(List.mem_replicate.mp h).2,
    (List.mem_replicate.mp h).2.symm ▸ enumerate_at v A g f hm'⟩

theorem contains_jet (hk : 0 < κ) (sub : A.panelCuts v.resPrime ⊆ C)
    (h : Fits Y (enumerate v A f) b t) (hr : Ready T) (hx : M.Typed I x)
    (hS : ∀ g J, x ∈ deliveries S I κ g⁻¹ (Band.scale (J:A.Piece).val κ hk) (f g J) t) :
    Jet.Scalar.reading I M x (actual T I Y (enumerate v A f) t) ≤ S.read Z := by
  refine Read.le_iff.mpr fun W w hw => (sees I hx).mpr ⟨hw.assigns,?_⟩
  have ht : W.Typed I (fun i a => x (w i a)) :=
    hw.assigns.typed (f:=fun _ => x) (Filter.Eventually.of_forall fun _ => hx)
  have hz := hw.assigns.zero.map (fun _ => x)
  refine World.supplies_full.mp (Frame.supply_lit (T:=T) (c:=.full I) ht hz ?_)
  let y := T.push W (fun i a => x (w i a))
  have h₀ : W.Supplies (.full I) ⊥ y := World.supplies_bot.mpr (World.has_tap.mpr
    ⟨ht.map (fun i => T.global i),hz.map (fun i => T.global i)⟩)
  refine (World.supplies_finset_sup h₀).mpr fun D hD =>
    (World.supplies_finset_sup h₀).mpr fun i hi => ?_
  have hi' := List.mem_toFinset.mp hi
  obtain ⟨g,J,m,hm,rfl,he⟩ := active_slot hi'
  obtain ⟨hf,hs,hb⟩ := h D hD
  have h₁ : m ≤ b.shifts := hs _ hi'
  have h₂ : 2*(enumerate v A f (sample D)).count (location v m g) ≤ b.n :=
    (Nat.mul_le_mul_left _ (List.count_le_length ..)).trans hb
  rw [he] at h₂ ⊢
  have hg : (Strip.rect b D t).Wants (freq v κ m) (J.val.scale κ hk) t := by
    refine ⟨hf.ceil,fun u _ hn => hf.onBand fun hh => hn ?_⟩
    rw [freq,mul_assoc,Band.mul_mem_scale]
    rw [A.hits_const (Y.clean D hD) sub (sample_mem D) hh] at hm
    exact (mem_filter.mp hm).2
  exact supplied (c:=.full I) (hS g J) hr hw m h₁ h₂ _ hg

#print axioms contains_jet
end ErdosWoods.Comparison.Orders.Radicals
