import SelectedPacket
import SelectedContactCost
import SelectedContact

/-!
# Integrating the scalar contacts in the relative prism

The valuation at the higher frequency is discounted by that frequency's
prime power. Hence the interaction of the actual packet has reciprocal
integral equal to the precomputed contact, in units of log p.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Orders.Symmetric
open ErdosWoods.Comparison.Four.Spectral (Size)
open scoped Classical

variable {t : ℚ} {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

theorem discount {K : Type} [Field K] [NumberField K] (P : Prism p K)
    (i : Slot p K) {x : P.R} {a : ℝ} (h : VExact p.val (P.ev i x) a) :
    P.w i x = a * log p.val / (p.val:ℝ)^i.1 := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [Prism.w,h,Real.log_rpow hp,neg_mul,neg_neg]

variable (r : Radicals t E) (P : Prism p r.coeff) (ι : E →+* ℂ_[p])

theorem level_contact (i : ℕ) :
    contact P (i,r.branch ι false) (i,r.branch ι true) =
      Local.delta p.val * log p.val / (p.val:ℝ)^i :=
  discount P _ (r.eta_exact P i ((r.branch ι).injective.ne (by decide)))

theorem shifted_contact (i e : ℕ) (b c : Bool) :
    contact P (i+(e+1),r.branch ι b) (i,r.branch ι c) =
      Relative.contactVal p.val (p.val^(e+1)) b c * log p.val / (p.val:ℝ)^(i+(e+1)) :=
  discount P _ (Relative.contact r P ι i (e+1) b c (Nat.succ_pos _))

variable (s : Size)

theorem pointwise_interaction {u : ℝ} (hu : 1 ≤ u) :
    interaction P (packet s p (r.branch ι) u) = log p.val * contactPeriod s p u := by
  rw [interaction_expansion s p (r.branch ι) P hu,contactPeriod,mul_add]
  simp_rw [level_contact,shifted_contact,pairPeriod,overlapPeriod,Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [Nat.add_zero]; ring
  · exact sum_congr rfl fun e _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring

theorem interaction_total :
    Total 1 p.val (fun u => interaction P (packet s p (r.branch ι) u))
      (log p.val * Prices.contact s p.val) := by
  apply ((contactPeriod_total s p).scale (log p.val)).onBand (by exact_mod_cast p.prop.one_le)
  exact fun _ h => (pointwise_interaction r P ι s h.1).symm

#print axioms interaction_total
end ErdosWoods.Comparison.Orders.Haar
