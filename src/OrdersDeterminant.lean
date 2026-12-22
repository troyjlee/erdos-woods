import OrdersClearLift
import OrdersStageMass

/-!
# Determinant charge before and after integral clearing

The shifted valuation of a field element uses exactly the same factor
p^(-s) as the period ring valuation. A denominator clearing a matrix
of rank r contributes r copies of its shifted valuation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {q : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}

variable {X : γ → Column N → K} {Y : γ → Column N → 𝓞 K}
variable {m d : 𝓞 K} {o : Column N → ℕ} {A : β → Pairing (𝓞 K)}
variable {H : Lift X q o (fun a => (A a).map (algebraMap (𝓞 K) K)) 1}


def shiftedValue (s : Jets.Slot p K) (x : K) := -Real.log ‖s.2 x‖ / p.val ^ s.1

omit [NumberField K] in
theorem shiftedValue_mul (s : Jets.Slot p K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    shiftedValue s (x*y) = shiftedValue s x + shiftedValue s y := by
  rw [shiftedValue,shiftedValue,shiftedValue,map_mul,norm_mul,Real.log_mul
    (norm_ne_zero_iff.mpr ((map_ne_zero_iff s.2 s.2.injective).mpr hx)) (norm_ne_zero_iff.mpr ((map_ne_zero_iff s.2 s.2.injective).mpr hy))]
  ring

omit [NumberField K] in
theorem shiftedValue_power (s : Jets.Slot p K) (x : K) (j : ℕ) :
    shiftedValue s (x^j) = j * shiftedValue s x := by
  rw [shiftedValue,shiftedValue,map_pow,norm_pow,Real.log_pow]
  ring

theorem shiftedValue_of (P : Prism p K) (s : Jets.Slot p K) (x : 𝓞 K) :
    shiftedValue s (algebraMap (𝓞 K) K x) = P.w s (P.of x) := by
  rw [shiftedValue, Prism.w, P.ev_of]

def multiple (H : Lift X q o (fun a => (A a).map (algebraMap (𝓞 K) K)) 1) (n : ℕ) :=
  ∏ j ∈ Finset.range n, (H.layer (j+1) (Nat.succ_pos _)).C.det

omit [NumberField K] in
theorem multiple_ne (H : Lift X q o (fun a => (A a).map (algebraMap (𝓞 K) K)) 1)
    (n : ℕ) : multiple H n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Change.ne _

omit [NumberField K] in
theorem shiftedValue_multiple (s : Jets.Slot p K)
    (H : Lift X q o (fun a => (A a).map (algebraMap (𝓞 K) K)) 1) (n : ℕ) :
    shiftedValue s (multiple H n) =
      ∑ j ∈ Finset.range n, shiftedValue s (H.layer (j+1) (Nat.succ_pos _)).C.det := by
  induction n with
  | zero => simp [shiftedValue,multiple]
  | succ n ih =>
    rw [multiple,Finset.prod_range_succ,Finset.sum_range_succ,← ih]
    exact shiftedValue_mul s (multiple_ne H n) (Change.ne _)

theorem integral_determinant (P : Prism p K) (s : Jets.Slot p K)
    (hd : d ≠ 0) (C : H.Integral m d Y) (hn : ∀ i, q i ≤ n) :
    determinantCharge P s C.data.layer n =
      shiftedValue s (multiple H n) + (∑ i, (q i : ℝ)) * P.w s (P.of d) := by
  rw [determinantCharge,shiftedValue_multiple,← Stage.active_total hn,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd' := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hd
  rw [← shiftedValue_of, C.det, shiftedValue_mul s (pow_ne_zero _ hd') (Change.ne _),
    shiftedValue_power,shiftedValue_of P,add_comm]

#print axioms integral_determinant
end ErdosWoods.Comparison.Orders.Jet
