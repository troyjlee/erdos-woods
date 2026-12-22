import SelectedNullFlatten

/-!
# Diagonal and conjugate terms against an arbitrary test
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}


variable (z : Weight A E)

variable (I J : A.Piece) (c : Gal(E/ℚ))

def orbitProduct (z : Weight A E) := ∑ g, (z g I:ℝ)*z (c*g) J

omit [IsGalois ℚ E] in
theorem orbit_cross (hc : c*c=1) :
    delta (orbitProduct A I J c) (r.strands A w) z =
      (∑ g, (z g I:ℝ)*r.strands A w (c*g) J) +
      (∑ g, (z g J:ℝ)*r.strands A w (c*g) I) := by
  have he := Equiv.sum_comp (Equiv.mulLeft c)
    (fun g => (z g J:ℝ)*r.strands A w (c*g) I)
  rw [delta,orbitProduct,orbitProduct,orbitProduct,← he,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  simp only [Equiv.coe_mulLeft,← mul_assoc,hc,one_mul,Pi.add_apply,Nat.cast_add]
  ring

theorem orbit_flat (hc : c*c=1)
    (hs : ∀ g h, r.shade g = r.shade h → r.shade (c*g) = r.shade (c*h)) :
    r.Flat A w z (orbitProduct A I J c) := by
  rw [Flat,r.orbit_cross A w _ I J c hc,r.orbit_cross A w _ I J c hc,mul_add]
  exact congrArg₂ (·+·)
    (r.flat_sum A z I (K:= fun g => (r.strands A w (c*g) J:ℝ))
      (fun g h e => by simp [strands,hs g h e]))
    (r.flat_sum A z J (K:= fun g => (r.strands A w (c*g) I:ℝ))
      (fun g h e => by simp [strands,hs g h e]))

theorem self_flat :
    r.Flat A w z (fun a => ∑ g, (a g I:ℝ)*a g J) := by
  simpa [Flat,delta,orbitProduct] using r.orbit_flat A w z I J 1 (by simp) (by simp)

theorem gamma_flat : r.Flat A w z (meanGamma A) := by
  unfold meanGamma
  simp only [div_eq_mul_inv]
  apply r.flat_smul
  apply r.flat_sum_of
  intro σ _
  unfold boardGamma
  apply r.flat_sum_of
  intro I _
  apply r.flat_sum_of
  intro J _
  apply r.flat_add
  · exact r.flat_smul A w z _ (r.self_flat A w z I J)
  · refine r.flat_smul A w z _ (r.orbit_flat A w z I J (starAuto σ) (starAuto_sq σ) ?_)
    intro g h e
    rw [r.swapped _ _ σ (starAuto_apply σ),r.swapped _ _ σ (starAuto_apply σ),e]

theorem square_flat : r.Flat A w z (boardSquare A) := by
  have h (a : Weight A E) :
      boardSquare A a = ∑ I, (∑ g, (a g I:ℝ)*a g I)*I.val.width := by
    unfold boardSquare Layout.average
    rw [sum_comm]
    simp only [sum_mul,sq]
  rw [show boardSquare (E:=E) A = (fun a : Weight A E => ∑ I, (∑ g, (a g I:ℝ)*a g I)*I.val.width) from funext h]
  apply r.flat_sum_of
  exact fun i _ => r.flat_smul A w z _ (r.self_flat A w z i i)

theorem product_flat :
    r.Flat A w z (fun a => boardLength A a * boardMass A a) := by
  have hl := r.flat_board A z (fun _ I => I.val.len) (by simp)
  have hm := r.flat_board A z (fun _ I => I.val.width) (by simp)
  change boardLength A _ = _ * boardLength A z at hl
  change boardMass A _ = _ * boardMass A z at hm
  have hl' (a b : Weight A E) : boardLength A (a+b) = boardLength A a + boardLength A b := by
    simp only [boardLength,Layout.logarithmic,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
  have hm' (a b : Weight A E) : boardMass A (a+b) = boardMass A a + boardMass A b := by
    simp only [boardMass,Layout.average,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
  simp only [Flat,delta,hm',hl',hl,hm]
  ring

#print axioms gamma_flat
#print axioms product_flat
end ErdosWoods.Comparison.Orders.Radicals
