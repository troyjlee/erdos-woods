import OrdersWindows
import OAI.NumberTheory.Beal.NeutralSubstitution
import OAI.NumberTheory.Beal.PrimeEstimate.Main
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith
open Cone NeutralSubstitution Filter

/-!
The exact endpoint of the neutral-substitution argument available in
`OAI.NumberTheory.Beal`. One may take arbitrary additional simultaneous
pure marker tests in `T`. The signals whose directions change are still
pairs of probes satisfying `Supply` for one fixed band and flag.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Window

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}

open scoped Classical

theorem compare_neutral (b : Window K A) (P : WindowPrice.System K)
    (s : Spectral.Input K) (Y : Signals K A J) (T : Test K A)
    (large : Y.Large s) (pure : T.Pure) {δ : ℝ} (gap : 0 < δ)
    (supply : ∀ᶠ v in cofinite, Supply s Y T b.pos δ v)
    (S H : Finset (FinPlace K)) (support : ∀ v, (s.flag v).w ≠ 0 → v ∈ S)
    (disj : Disjoint S H) (places : b.places = S ∪ H) (cap gain : FinPlace K → ℝ)
    (lab : b.Readings (fun v => T + if v ∈ S then Y.flagTaps (s.flag v) else Y.taps 0)
      cap gain) :
    ∑ v ∈ b.places, v.place.weight * b.net P.C
      (fun _ => P.C.cost (T + Y.taps 0)) cap gain v ≤
    P.C.cost (T + Y.taps s.band.width) - P.C.cost (T + Y.taps 0) +
       b.κ * (T.fee + b.enlarged.fee) := by
  have := Cone.costs
  have := bose
  have := profiles
  have := Jets.jets K
  rw [mul_add, ← add_assoc]
  refine b.compare P _ _ _ _ _ lab ?_
  rw [places, Finset.sum_union disj]
  refine le_of_eq_of_le (congrArg₂ (· + ·) ?_ ?_)
    (NeutralSubstitution.rule PrimeEstimate.result P s Y T large pure b.pos gap
      supply S H support disj)
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · exact Finset.sum_congr rfl fun v hv => by simp [Finset.disjoint_right.mp disj hv]

#print axioms compare_neutral
end ErdosWoods.Comparison.Orders.Window
