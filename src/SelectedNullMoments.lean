import SelectedNullTotals

/-!
# Product and square of a two-channel scalar

The linear integrals involve only the trivial mode. The quadratic one
is the sum of the two squares, by orthogonality at each frequency.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

namespace Paired
variable {w : Bool → F.Piece → ℕ} {f : Mode → ℕ → ℝ} (h : Paired F w D H N f)
include h

theorem square_eq (k : Mode) :
    F.average (fun I => (stripe F w k I)^2) = squares D H N (f k) := by
  let z := stripe F w k
  have hr : Represents D (D*H*N) (fun n => (f k n)^2) univ
      (fun I : F.Piece => I.val.lo) (fun I => I.val.hi) (fun I => (z I)^2) := by
    refine ⟨(h.represents k).pos,fun I _ => I.val.lt,fun u => ?_⟩
    have he : F.step (fun I => z I ^ 2) u = (F.step z u)^2 := by
      by_cases hu : u ∈ F.domain
      · obtain ⟨I,hI,hi⟩ := F.cells.cover _ hu
        let J : F.Piece := ⟨I,hI⟩
        rw [F.step_here _ (I:=J) hi,F.step_here _ (I:=J) hi]
      have hz (v : F.Piece → ℝ) : F.step v u = 0 :=
        sum_eq_zero fun I _ => ite_eq_right fun hi => hu (F.cells.under _ I.property hi)
      rw [hz,hz,zero_pow (by decide : 2 ≠ 0)]
    rw [show F.step z u = _ from h.hits k u] at he
    simpa only [Layout.step,Band.mem_iff,Set.mem_Ico,grid,ite_pow,zero_pow
      (by decide : 2 ≠ 0)] using he
  simpa only [Layout.average,squares,pair,Nat.div_one,mass,sq] using! hr.mass

end Paired
end ErdosWoods.Comparison.Orders.Null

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

def boardMass (z : Weight A E) := ∑ g, A.average fun I => (z g I:ℝ)
def boardLength (z : Weight A E) := ∑ g, A.logarithmic fun I => (z g I:ℝ)
def boardSquare (z : Weight A E) := ∑ g, A.average fun I => (z g I:ℝ)^2

theorem strand_linear (I : A.Piece) :
    (∑ g, (r.strands A w g I:ℝ)) = Fintype.card Gal(E/ℚ) * stripe A w .principal I := by
  let z := fun b => (w b I:ℝ)
  change (∑ g, z (r.shade g)) = Fintype.card Gal(E/ℚ) * component .principal z
  simp_rw [fun g => r.decompose g z]
  rw [sum_add_distrib,← sum_mul,r.color_zero,zero_mul,add_zero,sum_const,card_univ,nsmul_eq_mul]

theorem strand_square (I : A.Piece) :
    (∑ g, (r.strands A w g I:ℝ)^2) = Fintype.card Gal(E/ℚ) *
      (stripe A w .principal I ^ 2 + stripe A w .twisted I ^ 2) := by
  simpa only [sq] using! r.color_mul (fun b => (w b I:ℝ)) (fun b => (w b I:ℝ))

variable (h : Null.Paired A w D H N f)
include h

theorem board_mass :
    boardMass A (r.strands A w) = Fintype.card Gal(E/ℚ) * (D * Null.mass (D*H*N) (f .principal)) := by
  rw [←h.mass_eq,boardMass]
  unfold Layout.average
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun I _ => by rw [← sum_mul,r.strand_linear,mul_assoc]

theorem board_length :
    boardLength A (r.strands A w) = Fintype.card Gal(E/ℚ) * Null.length (D*H*N) (f .principal) := by
  rw [←h.length_eq,boardLength]
  unfold Layout.logarithmic
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun I _ => by rw [← sum_mul,r.strand_linear,mul_assoc]

theorem board_square :
    boardSquare A (r.strands A w) = Fintype.card Gal(E/ℚ) * Null.normSq D H N f := by
  rw [Null.normSq,←h.square_eq,←h.square_eq,boardSquare]
  unfold Layout.average
  rw [sum_comm,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_mul,r.strand_square]
  ring

#print axioms board_square
end ErdosWoods.Comparison.Orders.Radicals
