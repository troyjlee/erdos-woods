import SpectralBalance
import SelectedNullMoments

/-!
# Squared layer masses on an enlarged frequency grid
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
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

open Haar

omit [IsGalois ℚ E] in
theorem main_square (b : Bool) {M : ℕ} (hM : A.domain.hi = M) :
    A.average (fun I => (A.main (b,I):ℝ)^2) = (Finite.square s (power b):ℝ) := by
  have hi : limit s ≤ M := by
    have h := A.high
    rw [hM] at h
    exact_mod_cast h
  have hp : Total A.domain.lo A.domain.hi (fun z => (order s b z:ℝ)^2)
      (Finite.square s (power b) : ℝ) := by
    rw [A.start,hM]
    simpa only [Nat.cast_one,div_one,diagonal,sq] using
      (overlap_total s b b (q:=1) hi (by unfold limit at hi; omega) (by decide))
  have h := A.cells.estimate_exact hp (by
    intro I hI u hu v hv
    rw [A.order_const b hI hu hv])
  rw [← h,Division.estimate,← Finset.sum_coe_sort A.cells.parts]
  unfold Layout.average Layout.main
  exact sum_congr rfl fun _ _ => by ring

omit [IsGalois ℚ E] in
theorem follows_square (h : A.Follows t L H N f) :
    A.average (fun I => (t I:ℝ)^2) = Null.squares L H N f := by
  let z := fun I => (t I:ℝ)
  have hr : Null.Represents L (L*H*N) (fun i => (f i)^2) univ
      (fun I : A.Piece => I.val.lo) (fun I => I.val.hi) (fun I => (z I)^2) := by
    refine ⟨h.represents.pos,fun I _ => I.val.lt,fun u => ?_⟩
    have he : A.step (fun I => z I ^ 2) u = (A.step z u)^2 := by
      by_cases hu : u ∈ A.domain
      · obtain ⟨I,hI,hi⟩ := A.cells.cover _ hu
        let J : A.Piece := ⟨I,hI⟩
        rw [A.step_here _ (I:=J) hi,A.step_here _ (I:=J) hi]
      have hz (v : A.Piece → ℝ) : A.step v u = 0 :=
        sum_eq_zero fun I _ => ite_eq_right fun hi => hu (A.cells.under _ I.property hi)
      rw [hz,hz,zero_pow (by decide : 2 ≠ 0)]
    rw [show A.step z u = _ from (A.step_cast t u).symm.trans (h.hits u)] at he
    simpa only [Layout.step,Band.mem_iff,Set.mem_Ico,Null.grid,ite_pow,zero_pow
      (by decide : 2 ≠ 0)] using he
  simpa only [Layout.average,Null.squares,Null.pair,Nat.div_one,Null.mass,sq] using! hr.mass

theorem primary_square (h : A.Follows t L H N f) :
    totalOn A (fun x : Board E A => (A.main (r.cellLabel A x.1 x.2):ℝ)^2) =
      r.lifts.degree * squareMass s := by
  rw [squareMass,← r.lifts.sum (fun b => (Finite.square s (power b):ℝ)),totalOn]
  exact sum_congr rfl fun g _ => main_square A (r.col g) h.endpoint

#print axioms primary_square
end ErdosWoods.Comparison.Orders.Radicals
