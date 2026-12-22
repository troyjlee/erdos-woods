import SelectedBlock
import SelectedDifferent

/-!
# Integrated contact change of coefficients

Both sides may request the relative packet in any order, in particular
in reverse frequency order for the elimination convention.  Costs here
carry log p, i.e. they are expressed in natural-log units.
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
open ErdosWoods.Comparison.Four.Spectral (Size)

theorem interaction_perm (P : Prism p F) {L M : List (Slot p F)} (h : L.Perm M) :
    interaction P L = interaction P M := by
  have hp (i : Slot p F) : prior P i L = prior P i M := by
    rw [prior,prior,others,others,(h.map _).prod_eq]
  rw [interaction,cross,interaction,cross]
  simp_rw [hp]
  rw [(h.map _).sum_eq]

theorem correction_perm (E : Type) [Field E] [NumberField E] (P : Prism p F)
    {L M : List (Slot p F)} (h : L.Perm M) :
    correction E P L = correction E P M := by
  have hfin : L.toFinset = M.toFinset := by ext; simp only [List.mem_toFinset,h.mem_iff]
  simp only [correction,hfin,h.count_eq]

variable {t : ℚ} (r : Radicals t E) (P : Prism p r.coeff)
  (ι : E →+* ℂ_[p]) (s : Size)

def change (s : Size) (p : Nat.Primes) (E : Type) [Field E] [NumberField E] : ℝ :=
  (∑ b : Bool, (Descent.different p E - Local.delta p.val * log p.val) *
    Four.Spectral.Finite.square s (power b)) / 2

theorem correction_total :
    Total 1 p.val (fun u => correction E P (packet s p (r.branch ι) u)) (change s p E) := by
  let c := Descent.different p E - Local.delta p.val * log p.val
  have he : change s p E = 1/2 * ∑ b : Bool, c *
      Four.Spectral.Finite.square s (power b) := by unfold change c; ring
  rw [he]
  refine ((Total.sum univ _ _ fun b _ => (squarePeriod_total s p b).scale c).scale (1/2)).onBand
    (by exact_mod_cast p.prop.one_le) ?_
  intro u hu
  rw [correction, packet_sum s (r.branch ι) hu.1 (fun i n => (n:ℝ)^2 * excess E P i)
    (by simp),one_div,div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [excess,Prism.w,r.coeta_log]
  simp only [c]
  ring

variable [IsGalois ℚ E] (m : Restriction r.coeff.val.toRingHom P Q) (h : Homogeneous Q)

include m h in
theorem contact_total (L : ℝ → List (Slot p r.coeff))
    (hL : ∀ u, (L u).Perm (packet s p (r.branch ι) u)) :
    Total 1 p.val (fun u => interaction Q (expand r.coeff.val.toRingHom (L u)))
      (r.lifts.degree * (log p.val * Prices.contact s p.val + change s p E)) := by
  refine (((interaction_total r P ι s).add (correction_total r P ι s)).scale _).replace ?_
  intro u
  rw [interaction_expand m h (block_length r ι),interaction_perm _ (hL u),correction_perm E P (hL u)]

end ErdosWoods.Comparison.Orders.Descent
