import OrdersCooling
import OrdersMarkers

/-!
# Linear closure of simultaneous jets

A cleared relation is enough at large primes. The lossless denominator
step here uses the literal tap at floor zero, plus the unit calculation
for arbitrary slot orders.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]

variable {τ : Gal(K/ℚ)} {j : ℕ} {x y : W.Val (fun _ => 𝓞 K)}
omit [IsGalois ℚ K] in
theorem Sends.add (hx : Sends L W c τ D j t x) (hy : Sends L W c τ D j t y) :
    Sends L W c τ D j t (x + y) := by
  intro P b T h hs hj g hg
  rw [map_add]
  exact (hx T h hs hj _ hg).add (hy T h hs hj _ hg)

omit [IsGalois ℚ K] in
theorem Sends.smul (hx : Sends L W c τ D j t x) (z : 𝓞 K) :
    Sends L W c τ D j t (z • x) := by
  intro P b T h hs hj g hg
  exact Frame.supply_smul (T.stable_jet _ _ _ _) (hx T h hs hj _ hg) z

omit [IsGalois ℚ K] in
theorem Sends.zero : Sends L W c τ D j t 0 := by
  intro P b T _ _ _ g _
  rw [map_zero]
  exact World.has_zero

omit [IsGalois ℚ K] in
theorem Sends.tap (hx : W.HasTapMod c t 0 x) : Sends L W c τ D j t x := by
  intro P b T _ _ _ g hg
  exact Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx

omit [IsGalois ℚ K] in
theorem Sends.clear {d : 𝓞 K} (hd : v.abv (τ⁻¹ d) = 1)
    (hf : W.HasTapMod c 0 0 x)
    (h : Sends L W c τ D j t (d • x)) : Sends L W c τ D j t x := by
  intro P b T hT hs hj g hg
  have hu : ‖P.ev (0,emb v τ) (P.of d)‖ = 1 := by
    rw [Prism.ev_of]
    exact (emb_norm v τ d).trans hd
  rw [← Jet.unit T c.J (s:=(0,emb v τ)) (Nat.zero_le _) hj hu g,
      Coeff.star,World.supplies_pull]
  refine ⟨Frame.supply_exact (BProbe.ceil_bot le_rfl) hf, ?_⟩
  · have ht := h T hT hs hj g hg
    rw [Frame.push_smul] at ht
    exact ht.congr ((T.compatible d).mono fun i hi => funext fun w =>
      congrArg (· * T.push W x i w) hi.symm)

omit [IsGalois ℚ K] in
theorem Sends.level_zero (hf : W.HasTapMod c 0 0 x) : Sends L W c τ D 0 t x := by
  intro P b T _ _ _ g _
  rw [T.jet_zero c.J (Nat.zero_le _)]
  exact Frame.supply_exact (BProbe.ceil_bot le_rfl) hf

#print axioms Sends.clear
end ErdosWoods.Comparison.Orders.Discount
