import SelectedNullPrimes

/-!
# The scalar energy identity on a rational mesh
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout

open Null Haar OAI.NumberTheory.Beal Finset Real
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
variable {s : Size} (A : Layout s)

def gridCharge (t : A.Piece → ℕ) (D H N : ℕ) (f : ℕ → ℝ) (B : Finset ℕ) :=
  A.arch t + A.logarithmic (fun I => (t I:ℝ)) * A.average (fun I => (t I:ℝ)) -
    ∑ p ∈ B, Null.localContact D H N A.last p f

namespace Follows
variable {A} {t : A.Piece → ℕ} {D H N : ℕ} {f : ℕ → ℝ} (h : A.Follows t D H N f)

include h
theorem represents :
    Null.Represents D (D*H*N) f univ
      (fun I : A.Piece => I.val.lo) (fun I => I.val.hi) (fun I => (t I:ℝ)) := by
  refine ⟨by exact_mod_cast h.resolution,fun I _ => I.val.lt,fun z => ?_⟩
  simpa only [step,Band.mem_iff,Set.mem_Ico] using (A.step_cast t z).symm.trans (h.hits z)

theorem average_eq : A.average (fun I => (t I:ℝ)) = D * Null.mass (D*H*N) f :=
  h.represents.mass

theorem logarithmic_eq : A.logarithmic (fun I => (t I:ℝ)) = Null.length (D*H*N) f := by
  unfold logarithmic
  simp_rw [Band.len_eq]
  exact h.represents.length

theorem arch_eq : A.arch t = D * Null.arch .principal (D*H*N) f f := by
  simpa only [arch,principal_kernel] using! h.represents.arch h.represents .principal

theorem charge_eq {B : Finset ℕ} (hB : Trace.Covers B H N) :
    A.gridCharge t D H N f B = D * Null.energy .principal (D*H*N) f := by
  rw [gridCharge,h.arch_eq,h.logarithmic_eq,h.average_eq,
    principal_sum h.resolution hB h.large h.low]
  simp only [energy,Mode.disc,Mode.pole]
  ring

end Follows
end ErdosWoods.Comparison.Orders.Discount.Layout
