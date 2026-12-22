import SpectralTariff
import OrdersAssignment

/-!
# Alignment of the pole labels with their absolute slots

The embedding of the jet at g composes the reference embedding
with g. A marker labelled by τ uses τ⁻¹. We therefore use label
g⁻¹ and verify the row, column, order and entire frequency interval.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


omit [IsGalois ℚ E] in
theorem col_inverse : r.col g⁻¹ = r.col g := by
  have he : g.symm r.trace = r.trace ↔ g r.trace = r.trace := by
    rw [← g.injective.eq_iff]
    rw [AlgEquiv.apply_symm_apply,eq_comm]
  simp [col,he]

theorem location_emb (i : ℕ) : location v i g = (i,emb v g⁻¹) := rfl

def channelPole (a : Channel A E n) : Pole E (Rows n) where
  label := a.1⁻¹
  band := a.2.1.val
  order := r.depthAt A t n a
  row := r.observe A n a

omit [IsGalois ℚ E] in
theorem channel_pole (a : Channel A E n) {w : ℝ} (hw : 0 ≤ w) :
    r.channelPole A t n a = (r.sheet A t n hw).pole n a.1⁻¹
      (r.cellLabel A a.1 a.2.1) a.2.2 := by
  simp only [channelPole,depthAt,primaries,offsets,Sheet.pole,sheet,observe,rowAt]
  rw [Nat.add_comm]
  rfl

omit [IsGalois ℚ E] in
theorem channel_mem (a : Channel A E n) {w : ℝ} (hw : 0 ≤ w) :
    r.channelPole A t n a ∈ (r.sheet A t n hw).poles r n :=
  ⟨a.1⁻¹,r.cellLabel A a.1 a.2.1,a.2.2,r.col_inverse a.1,r.channel_pole A t n a hw⟩

theorem channel_index (sub : A.panelCuts v.resPrime ⊆ C) {B : Band} (hB : B ∈ Y.parts)
    (a : Channel A E n) (x : Position E) (hx : x ∈ (r.channels v A D t n Y).index B a) :
    ∃ k : ℕ, (r.channels v A D t n Y).slot x = (k,emb v (r.channelPole A t n a).label) ∧
      (r.channels v A D t n Y).depth B a x = (r.channelPole A t n a).order ∧
      ∀ z ∈ B, (v.resPrime.val:ℝ)^k*z ∈ (r.channelPole A t n a).band := by
  dsimp only [channels] at hx
  split at hx
  next =>
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    refine ⟨k,(slot_index v a.1 k).trans (location_emb v a.1 k),rfl,?_⟩
    intro z hz
    rw [A.hits_const (Y.clean B hB) sub (Haar.sample_mem B) hz a.2.1] at hk
    exact (mem_filter.mp hk).2
  next => simp at hx

theorem channel_matches (sub : A.panelCuts v.resPrime ⊆ C) :
    (r.channels v A D t n Y).Matches (fun a => a.1⁻¹) (fun a => a.2.1.val)
      (r.depthAt A t n) := by
  intro B hB a x hx
  obtain ⟨k,hk,hd,hh⟩ := r.channel_index v A D t n Y sub hB a x hx
  rw [hk]
  exact ⟨rfl,hd,hh⟩

#print axioms channel_matches
#print axioms channel_mem
end ErdosWoods.Comparison.Orders.Radicals
