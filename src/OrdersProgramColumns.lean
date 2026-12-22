import OrdersPicked

/-! An alphabet of fixed fees fits the depth budget of every sufficiently late program. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))




omit [DecidableEq α] in
theorem columns_late (symbol : α → Fin (k+1)) (S : Setup K D s m B ε)
    (M : Mesh ι) (A : Pattern K s k ι) :
    ∀ᶠ G : ℕ in atTop, ∀ l, ∀ _ : Program S M A G l, ∀ π₀ : α → ℝ,
      (∀ i, π₀ i = 0 ∨ π₀ i = whole m D l) →
      ∀ i, |column M A symbol π₀ i| ≤ depth G := by
  filter_upwards [eventually_all.mpr fun i => late |mass M (multiplicity A symbol) i /
    finrank ℚ K|] with G h
  intro l P π₀ hp i
  have hx : |π₀ i| ≤ (G:ℝ) := by
    rcases hp i with h|h
    · rw [h,abs_zero]; positivity
    rw [h,abs_of_nonneg]
    · exact P.cut
    have hD : 1 ≤ (D:ℝ) := by exact_mod_cast S.low.gt.le
    have hx := log_nonneg hD
    unfold whole
    positivity
  refine (abs_sub _ _).trans ((add_le_add (h i) hx).trans ?_)
  exact (show (G:ℝ) + G ≤ (G:ℝ)^2 from by nlinarith only [P.strong]).trans
    (power_le P.one (by decide : (2:ℕ) ≤ 6))

#print axioms columns_late
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
