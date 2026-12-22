import SpectralLayout
import SelectedMarks

/-!
# The exact weighted mass of an arbitrary marked subdivision

For every function on the original slots, reproduce its integral as a
sum over the new cells. The same calculation covers finite coordinates,
heights and the total order.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Haar Selected
open scoped Classical

namespace Layout
variable {s : Size} (A : Layout s)

def amount (s : Size) (C : Slot → ℝ) (b : Bool) (z : ℝ) :=
  (Haar.order s b z:ℝ) * (lookup s b z).elim 0 C

theorem amount_read (s : Size) (C : Slot → ℝ) (b : Bool) (z : ℝ) :
    amount s C b z = read s b z (fun x _ => C x) (fun _ => 2*C Size.mainSlot) := by
  let p : Nat.Primes := ⟨2,by decide⟩
  simpa only [amount,commonAt,readAt,Haar.multiplicity,active,pow_zero,one_mul] using
    commonAt_eq s p b 0 z C

theorem amount_total (C : Slot → ℝ) :
    Total A.domain.lo A.domain.hi (fun z => ∑ b, amount s C b z)
      (∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ) * C x) := by
  let F := fun x : Slot => fun _ : ℝ => C x
  let G := fun _ : ℝ => 2 * C Size.mainSlot
  have hf : s.Integrable F G :=
    .of_continuous (fun _ _ => continuous_const) continuous_const
  have he : s.layers F G = s.integrate F := by
    rw [Size.layers_eq hf.first s,Size.integrate_eq,Size.ordinaryIntegral]
    change _ + s.inner (fun _ => 2 * C Size.mainSlot) =
      _ + s.inner (fun _ => C Size.mainSlot)
    simp only [F,s.inner_const]
    ring
  have ht := read_total hf A.high
  rw [he,show s.integrate F = _ from integral_constant s C] at ht
  rw [A.start]
  exact ht.replace (fun _ => sum_congr rfl (fun b _ => (amount_read _ _ b _).symm))

theorem mark_total (C : Slot → ℝ) :
    (∑ a : A.Label, (A.main a:ℝ) * a.2.val.width * (A.mark a).elim 0 C) =
      ∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ)*C x := by
  have h := A.cells.estimate_exact (A.amount_total C) (by
    intro I hi u hu v hv
    apply sum_congr rfl
    intro b _
    rw [amount,amount,A.order_const b hi hu hv,A.lookup_const b hi hu hv])
  rw [← h,Division.estimate,Fintype.sum_prod_type]
  simp_rw [mul_sum]
  rw [sum_comm (s:=A.cells.parts)]
  apply sum_congr rfl
  intro b _
  rw [← Finset.sum_coe_sort A.cells.parts]
  apply sum_congr rfl
  intro I _
  unfold main mark amount
  ring

theorem amount_unit (s : Size) (b : Bool) (z : ℝ) :
    amount s (fun _ => 1) b z = Haar.order s b z := by
  rw [amount,order_lookup]
  cases lookup s b z <;> simp

theorem mass :
    (∑ a : A.Label, (A.main a:ℝ) * a.2.val.width) = (totalMass s:ℝ) := by
  have h := A.mark_total (fun _ => 1)
  simp only [mul_one] at h
  rw [combine] at h
  rw [totalMass,rat_sum]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro a _
  rw [mul_right_comm]
  exact congrArg (· * a.2.val.width) (amount_unit s a.1 (sample a.2)).symm

theorem positive (s : Size) : 0 < (totalMass s:ℝ) := by
  rw [totalMass,rat_sum,← combine s (fun x => (x.mass s:ℝ))]
  refine sum_pos' (fun b _ => sum_nonneg fun x hx => ?_) ⟨false,mem_univ _,?_⟩
  · exact_mod_cast (Slot.mass_pos (mem_slots.mp hx).1).le
  apply sum_pos'
  · exact fun x hx => by exact_mod_cast (Slot.mass_pos (mem_slots.mp hx).1).le
  exact ⟨Size.mainSlot,mem_slots.mpr ⟨s.main_mem,rfl⟩,by exact_mod_cast Slot.mass_pos s.main_mem⟩

#print axioms mass
end Layout
end ErdosWoods.Comparison.Orders.Discount
