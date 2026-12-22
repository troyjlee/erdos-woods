import SpectralPoolSection
import OrdersSweepLab

/-!
# Realizing the auxiliary residue alphabet in the sweep
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary.Pool
open NumberField Finset Module Real Filter
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
open Tree.Sweep.Bands
open scoped Classical
variable {I : Type} [Fintype I] {G : ℕ} (P : Pool I G)
  (K : Type) [Field K] [NumberField K]

abbrev field (j : P.Places K) := Res (P.atPlace K j)
abbrev reduce (j : P.Places K) : 𝓞 K →+ P.field K j :=
  (Res.red (P.atPlace K j)).toAddMonoidHom

variable {K} {v : FinPlace K} {m j : ℕ}

theorem prepared (hg : 1 ≤ G) (hp : (G:ℝ)^6 < log v.resPrime.val)
    (hu : v.abv (discr K) = 1) (hc : m.Coprime v.resPrime.val)
    (hm : ∀ i, ¬ (P.Q i).val ∣ m) :
    ReadyAt v (P.reduce K) m j (j * log v.resPrime.val + (G:ℝ)^6 + overhead K) := by
  refine ⟨hu,hc,fun i => ?_,P.section_bound K hg hp j⟩
  have hn : (m : Res (P.atPlace K i)) ≠ 0 := by
    rw [← map_natCast (Res.red (P.atPlace K i)),Ne,red_nat,P.rational]
    exact hm i.1
  intro x y h
  exact mul_left_cancel₀ hn (by simpa only [nsmul_eq_mul] using h)

#print axioms prepared

end ErdosWoods.Comparison.Orders.Auxiliary.Pool
