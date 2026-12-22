import SelectedExpansion
import SelectedMoving

/-!
# The integrated coefficient change in the two-column normalization

All costs in the pivot histories are in natural logarithms. A common
multiplier allows either these units or normalization by log p. We
separate the algebraic local identities from any choice of the
piecewise pivot-cost function.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

open Real Haar
open ErdosWoods.Comparison.Four.Spectral (Size weightIntegral)

variable {t : ℚ} (r : Radicals t E) (P : Prism p r.coeff) (ι : E →+* ℂ_[p])
  (s : Size) (L : ℝ → List (Slot p r.coeff))
  (hL : ∀ u, (L u).Perm (packet s p (r.branch ι) u))

include hL in
theorem shifted_total {x : ℝ → ℝ} {v : ℝ} (hx : Total 1 p.val x v) :
    Total 1 p.val (fun u => x u + correction E P (L u)) (v + change s p E) := by
  refine (hx.add (correction_total r P ι s)).replace fun u => ?_
  rw [correction_perm E P (hL u)]

variable [IsGalois ℚ E]

def volume (L : ℝ → List (Slot p r.coeff)) (x : ℝ → ℝ) (u : ℝ) :=
  r.lifts.degree * (x u + correction E P (L u))

include hL in
theorem volume_total {x : ℝ → ℝ} {v : ℝ} (hx : Total 1 p.val x v) :
    Total 1 p.val (volume r P L x) (r.lifts.degree * (v + change s p E)) :=
  (shifted_total r P ι s L hL hx).scale _

variable {P} {m : Restriction r.coeff.val.toRingHom P Q}

theorem volume_history (hom : Homogeneous Q)
    {u : ℝ} {D : Slot p r.coeff → Pairing P.R} {D' : Slot p E → Pairing Q.R}
    (ha : Agree Q (liftRows m D) D' (expand r.coeff.val.toRingHom (L u)))
    {x : ℝ → ℝ} {T : Pairing P.R} {y : ℕ → ℝ} (H : History P D (L u) T (x u) y)
    (ι : E →+* ℂ_[p]) :
    ∃ U y', History Q D' (expand r.coeff.val.toRingHom (L u)) U (volume r P L x u) y' :=
  ha.expand_history (block_length r ι) hom H

variable (P) (m : Restriction r.coeff.val.toRingHom P Q) (hom : Homogeneous Q)

include hL m hom in
theorem absolute_change {V : Type*} (a : Absolute V) (c : Columns V) (v : V)
    (k : ℝ) {x : ℝ → ℝ} {y : ℝ} (hx : Total 1 p.val x y)
    (hav : a.volume v = k * weightIntegral (volume r P L x) 1 p.val)
    (hac : a.contact v = k * weightIntegral (fun u =>
      interaction Q (expand r.coeff.val.toRingHom (L u))) 1 p.val)
    (had : a.different v = k * Descent.different p E)
    (hcv : c.volume v = k * y)
    (hcc : c.contact v = k * (log p.val * Prices.contact s p.val))
    (hcd : ∀ b, c.different v b = k * (Local.delta p.val * log p.val))
    (hsq : ∀ b, c.square b = Four.Spectral.Finite.square s (power b)) :
    a.Change c r.lifts v := by
  have he : a.extra c v = k * change s p E := by
    rw [Absolute.extra,change,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun b _ => by rw [had,hcd,hsq]; ring
  constructor
  · rw [hav,(volume_total r P ι s L hL hx).value,hcv,he]
    ring
  · rw [hac,(contact_total r P ι s m hom L hL).value,hcc,he]
    ring

end ErdosWoods.Comparison.Orders.Descent
