import OrdersSweepEntry
import OrdersFullOutput
import OrdersTensorUnit

/-! # The calibrated cost of an output panel -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount

open Implementation Shadow ProbeCalculus
variable {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K)) (A₀ : Method β m s)
    {R : Type} [Fintype R] (x : α → Source K m dir)
    (p : α → Track n c k) (hh : 0 ≤ ε)
    (Z : V.Display n c H g) (P : System K)
    (t N u : ℝ) (ℓ : ℕ)

def press (W : Matrix R α (𝓞 K)) (d' : R → ℝ) :=
  V.price β A₀ x p hh (Output.panel m W ℓ u d') Z P t N

theorem press_mono [Profiles] (W : Matrix R α (𝓞 K))
    {d₁ d₂ : R → ℝ} (hd : d₁ ≤ d₂) :
    V.press β A₀ x p hh Z P t N u ℓ W d₁ ≤ V.press β A₀ x p hh Z P t N u ℓ W d₂ := by
  unfold press price Method.fleet Method.amount
  exact panel_mono _ _ _ _ _ _ _ _ _ hd

theorem press_full [Profiles] [DecidableEq α] (W : Matrix R α (𝓞 K))
    (W' : Matrix α R (𝓞 K)) (h : W' * W = 1) (v : ℝ) :
    V.press β A₀ x p hh Z P t N u ℓ W (fun _ => v) =
      ∑ i, V.full β A₀ (x i) (p i) hh Z P t N u v ℓ := by
  unfold press price Method.fleet Method.amount
  rw [panel_equal _ _ _ _ _ _ _ _ _ W' h]
  exact sample_cost _ (V.histories β p) _ _ _ _ _ _ _ _ _

theorem method_bound (x : Source K m dir) (k : m) (z) (σ : K →+* ℂ) :
    ‖σ ((A₀.plan x).C.out k z : K)‖ ≤
      exp (A₀.length x + log (ModO.repConstant β+1)) := by
  have hc := ModO.repConstant_nonneg β
  rw [exp_add,exp_log (by positivity),mul_comm]
  exact (ModO.norm_le β _ σ (exp_pos _).le ((A₀.spec x).prep.short z k)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le)

#print axioms press_full
#print axioms method_bound
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
