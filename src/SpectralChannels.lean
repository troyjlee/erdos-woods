import SpectralEnumeration
import SelectedPanels
import SelectedSample
import OrdersOverlap

/-!
# The arithmetic channels of the two marked columns

One arithmetic observation has a fixed automorphism, global interval
and symmetric coordinate. Within each local panel we record all levels
which meet that interval and have positive depth. The marking of each
level agrees with its lifted row in the joint packet.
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


abbrev Position (E : Type) [Field E] [NumberField E] :=
  ℕ ×ₗ Fin (Fintype.card Gal(E/ℚ))

abbrev Channel (A : Layout s) (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  Gal(E/ℚ) × A.Piece × Rows n

def indexOf : ℕ ↪ Position E where
  toFun i := toLex (i,Fintype.equivFin _ g)
  inj' := fun _ _ he => congrArg (fun k : Position E => (ofLex k).1) he

omit [IsGalois ℚ E] in
@[simp] theorem indexOf_lt {i j : ℕ} : indexOf g i < indexOf g j ↔ i < j := by
  change toLex (i,Fintype.equivFin _ g) < toLex (j,Fintype.equivFin _ g) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp

def slotOf (k : Position E) : Jets.Slot v.resPrime E :=
  location v (ofLex k).1 ((Fintype.equivFin _).symm (ofLex k).2)

@[simp] theorem slot_index (i : ℕ) : slotOf v (indexOf g i) = location v i g := by
  change location v i ((Fintype.equivFin _).symm (Fintype.equivFin _ g)) = _
  rw [Equiv.symm_apply_apply]

theorem slot_inj : Function.Injective (slotOf v) := by
  intro x z he
  obtain ⟨h,e⟩ := location_inj v he
  exact ofLex.injective (Prod.ext h ((Fintype.equivFin _).symm.injective e))

def testAt : Jet.Panels (v := v) D.Q Band :=
  Y.testPanels (fun B => r.plainAt v D s (Haar.sample B))
    (fun B _ => r.plainAt_det v D s (Haar.sample B))
    (fun B => r.requests v s (Haar.sample B))
    (fun B => enumerate v A (r.offsets A t n) (Haar.sample B))

omit [IsGalois ℚ E] in
theorem one_sample {B : Band} (hB : B ∈ Y.parts) : 1 ≤ (Haar.sample B:ℝ) :=
  (Y.under B hB (Haar.sample_mem B)).1

def depthAt (a : Channel A E n) :=
  a.2.2.val * r.primaries A a.1 a.2.1 + r.offsets A t n a.1 a.2.1

def channels : Jet.Channels (r.testAt v A D t n Y) (Channel A E n) (Position E) where
  index B a := if 0 < r.depthAt A t n a then
    (A.hits v.resPrime (Haar.sample B) a.2.1).map (indexOf a.1) else ∅
  slot := slotOf v
  depth _ a _ := r.depthAt A t n a
  inj _ _ _ := (slot_inj v).injOn
  pos _ _ a _ h := by
    by_contra e
    simp [e] at h

def observe (a : Channel A E n) : Rows n → 𝓞 E := r.rowAt A a.1 a.2.1 a.2.2

theorem assigned : (r.channels v A D t n Y).Assigned (r.observe A n) := by
  intro B hB a x hx
  have hu := one_sample v Y hB
  change x ∈ (if 0 < r.depthAt A t n a then
    (A.hits v.resPrime (Haar.sample B) a.2.1).map (indexOf a.1) else ∅) at hx
  split at hx
  next hp =>
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    refine ⟨a.2.2,?_⟩
    let l := r.requests v s (Haar.sample B)
    let h := enumerate v A (r.offsets A t n) (Haar.sample B)
    change slotOf v (indexOf a.1 i) ∈ l ++ h ∧
      r.depthAt A t n a ≤ Jet.order l h (slotOf v (indexOf a.1 i)) a.2.2 ∧
      D.Q.of ∘ r.observe A n a =
        rho n (r.plainAt v D s (Haar.sample B) (slotOf v (indexOf a.1 i))) a.2.2
    rw [slot_index]
    have hm : l.count (location v i a.1) = r.primaries A a.1 a.2.1 :=
      r.count_main v A a.1 hu hi
    have he : h.count (location v i a.1) = r.offsets A t n a.1 a.2.1 :=
      enumerate_at v A a.1 _ hi
    refine ⟨?_,?_,r.row_at v A D a.1 hi a.2.2⟩
    · rw [← List.count_pos_iff,List.count_append,hm,he]
      unfold depthAt at hp
      by_contra! hf
      have : r.primaries A a.1 a.2.1 = 0 := by omega
      rw [this,Nat.mul_zero] at hp
      omega
    · rw [Jet.order,hm,he]
      exact le_rfl
  next => simp at hx

#print axioms assigned
end ErdosWoods.Comparison.Orders.Radicals
