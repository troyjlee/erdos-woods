module

public import Grid.Comparison.SixAdjacent
public import Grid.Comparison.SixSegments
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-! # Determinants of adjacent marks over any commutative ring -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral.Slot
open Finset
variable {R : Type*} [CommRing R]

theorem convolve_cast (x y : Slot) (j : ℕ) :
    (x.convolve y j:R) = ∑ r ∈ range (x.i+1), if r ≤ j ∧ j-r ≤ y.i then
    (x.coeff r:R) * y.coeff (y.i-(j-r)) else 0 := by
  simp [convolve,indices,list_range_sum]

theorem convolve_eq (x y : Slot) (t : R) :
    x.direct t * y.reversed t =
      ∑ j ∈ range (x.i+y.i+1), (x.convolve y j:R)*t^j := by
  unfold direct reversed evaluate
  simp_rw [convolve_cast,sum_mul]
  rw [sum_comm (s:=range (x.i+y.i+1))]
  refine sum_congr rfl fun r hr => ?_
  simp only [id_eq,mul_sum,ite_mul,zero_mul]
  rw [← sum_filter]
  have hr' := mem_range.mp hr
  refine sum_bij (fun a _ => r+(y.i-a)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter,mem_range]
    omega
  · intro a ha b hb h
    rw [mem_range] at ha hb
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    exact ⟨y.i-(j-r),mem_range.mpr (by omega),by omega⟩
  · intro a ha
    rw [mem_range] at ha
    rw [show y.i-(r+(y.i-a)-r) = a by omega,pow_add]
    ring

variable {s : Size} {x : Slot}

theorem lead_small (hx : x ∈ s.slots) (hi : x.i ≠ 0)
    {p : ℕ} (hp : p.Prime) (large : limit s < p) : ¬ p ∣ x.lead := by
  have a := adjacent hx
  rw [Adjacent,ite_eq_right hi] at a
  intro h
  have := (hp.dvd_factorial).mp (h.trans a.1)
  have := ranges hx
  unfold limit at large
  omega

theorem adjacent_identity (hx : x ∈ s.slots) (hi : x.i ≠ 0) (t : R) :
    x.direct t * x.previous.reversed t - x.previous.direct t * x.reversed t =
      x.lead * (1-t)^(x.i+x.previous.i) := by
  have a := adjacent hx
  rw [Adjacent,ite_eq_right hi] at a
  rw [convolve_eq,convolve_eq,Nat.add_comm x.previous.i x.i,
    ← sum_sub_distrib,show 1-t = -t+1 by ring,power_expansion (-t) (le_refl _),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e := a.2 j (List.mem_range.mpr (mem_range.mp hj))
  dsimp only at e
  rw [binom_eq] at e
  rw [neg_pow]
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · rw [ite_eq_left h] at e
    rw [e,show (-1:R)^j = 1 by
      convert (show (-1:R)^(2*(j/2)) = 1 by rw [pow_mul]; simp) using 2
      omega]
    push_cast
    ring
  · rw [ite_eq_right (by omega)] at e
    rw [e,show (-1:R)^j = -1 by
      convert (show (-1:R)^(2*(j/2)+1) = -1 by rw [pow_succ,pow_mul]; simp) using 2
      omega]
    push_cast
    ring

#print axioms adjacent_identity
end ErdosWoods.Comparison.Four.Spectral.Slot
