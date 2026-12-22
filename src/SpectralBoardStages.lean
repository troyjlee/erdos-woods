import SpectralSymmetricStage
import SpectralPoleMatch
import SelectedArchiveHorizon

/-!
# Realizing the board at every slot of a sampled panel
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

def stages (k : Index P.plan.process.grade) : Jet.Stage D.Q :=
  Option.elim (Index.forget _ k) (L₀.symmetric F (V.trace F) (2*m) (b₀ k))
    (fun l => (b₀ k).scalar (enumerate v F (Function.curry (P.residual l)) (sample Ω)))

theorem stages_matrix (hi : i ∈ F.hits v.resPrime (sample Ω) I)
    (k : Index P.plan.process.grade) :
    (P.stages L₀ b₀ k).matrix (location v i g) = (P.stencils (g,I) k).map D.Q.of := by
  change Option P.plan.Out at k
  cases k with
  | none => exact r.plain_at v F D g hi (V.trace F) (2*m) (le_refl 0)
  | some l => exact (Matrix.map_one (n:=Fin 2) D.Q.of (map_zero _) (map_one _)).symm

theorem stages_vector (hΩ : 1 ≤ (sample Ω:ℝ))
    (hi : i ∈ F.hits v.resPrime (sample Ω) I) :
    Jet.Stage.vector P.Dimensions (P.stages L₀ b₀) (location v i g) = P.vector (g,I) := by
  funext ⟨k,z⟩
  change Option P.plan.Out at k
  cases k with
  | none =>
    change z.val * (r.requests v s (sample Ω)).count (location v i g) +
      (enumerate v F (r.offsets F (V.trace F) (2*m)) (sample Ω)).count (location v i g) =
      P.vector (g,I) ⟨Index.main _,z⟩
    rw [r.count_main v F g hΩ hi,enumerate_at v F g _ hi,Nat.add_comm]
    exact (P.main_order (g,I) z).symm
  | some l =>
    change z.val * ([] : List (Jets.Slot v.resPrime E)).count (location v i g) +
      (enumerate v F (Function.curry (P.residual l)) (sample Ω)).count (location v i g) =
      P.residual l (g,I)
    rw [List.count_nil,mul_zero,zero_add,enumerate_at v F g _ hi]
    rfl

theorem stages_in (hΩ : 1 ≤ (sample Ω:ℝ)) (k : Index P.plan.process.grade) :
    ∀ z ∈ (P.stages L₀ b₀ k).main ++ (P.stages L₀ b₀ k).offset, z ∈ Archive.slots v F Ω := by
  have he (f : Weight F E) {z} (hz : z ∈ enumerate v F f (sample Ω)) :
      z ∈ Archive.slots v F Ω := by
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    rw [(List.mem_replicate.mp h).2]
    exact Archive.here v F (mem_toList.mp hi)
  change Option P.plan.Out at k
  cases k with
  | none =>
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact he _ ((r.request_perm v F hΩ).mem_iff.mp h)
    · exact he (r.offsets F (V.trace F) (2*m)) h
  | some l =>
    intro z hz
    exact he (Function.curry (P.residual l)) hz

#print axioms stages_matrix
#print axioms stages_vector
#print axioms stages_in


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
