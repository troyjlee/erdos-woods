import Three.Simplex.Zone

/-!
# Initial mass under the coupled sum constraint

Adapted from Project 11, P.M43350. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Simplex
open Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 w478944 w207321 w957165 w733344)
open w357961.w560388.w846893 (v973332)
open private w045199 w546481 from P.M43350

theorem gross {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {n : ℕ} {a e σ : ℝ} {width₀ : ℝ × ℝ} (S : Chart p dep n a e σ width₀) (D : Finset (v973332 dep)) :
    let P := parameters (Fintype.card (v973332 dep)) n a e σ width₀
    (w733344 (w957165 dep) (σ^2)).real
      (chamber P 6 (0 : v973332 dep → ℝ) D) ≤ w553964 (S.Z.G.v121055 (lattice p P D 0)) := by
  intro P
  set E := chamber P 6 (0 : v973332 dep → ℝ) D
  have hE : MeasurableSet E := chamber_measurable _ _ _ _
  have w749297 : (w733344 (w957165 dep) (σ ^ 2)).real E ≤ w553964 (S.Z.L.lift (S.X.C.cell E)) := by
    have w530496 : E ∩ P.w178482 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have w461796 : E ∩ (P.w178482 \ P.w682062) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : w553964 (S.X.C.cell E) = (w733344 (w957165 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.w950659 E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [w207321.M, w207321.v436134, ← S.X.C.w391559 _ _ hE P.w352401,
      ← S.X.C.w391559 _ _ hE (P.w352401.diff P.w041753), w530496, w461796,
      S.X.C.w476128, w629957, sub_zero, cell] at len
    linarith
  refine w749297.trans (w168669 ((S.Z.L.lift_le _ hE).trans (S.Z.G.w020777 ?_)))
  rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ -
  change w614340 p t ∈ zone P 3 0 D
  simpa only [show (6:ℝ)-3 = 3 by norm_num] using
    (thickening (z' := w614340 p t) hω hd)

end ErdosWoods.Three.Simplex
