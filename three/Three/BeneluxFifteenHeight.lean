import Three.BeneluxFifteenPower
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound

/-!
# Growth of exponent 99/29 under the center fifteenth-power cap

From V⁶ < 65536s³⁵ and 100sX² < 201V, eliminate s to get
X⁷⁰ < 2⁵²V²⁹. Multiplying by X²⁹ gives the stated inequality for Y.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Fifteen

private theorem combine {U V s c : ℕ} (vp : 0<V)
    (cmp : s*U < c*V) (p : V^6 < 65536*s^35) :
    U^6 < 65536*c^6*s^29 ∧ U^35 < 65536*c^35*V^29 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^6))
    calc
      _ = (s*U)^6 := by rw [mul_pow]
      _ < (c*V)^6 := Nat.pow_lt_pow_left cmp (by decide)
      _ ≤ c^6*(65536*s^35) := by rw [mul_pow];gcongr
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^35))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (V^6))
  calc
    _ = V^6*(s*U)^35 := by rw [mul_pow]
    _ < V^6*(c*V)^35 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left cmp (by decide)) (by positivity)
    _ ≤ (65536*s^35)*(c*V)^35 := by gcongr
    _ = _ := by ring

theorem height {X V s : ℕ} (high : 2^210≤X) (lo : 1155≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^14) :
    X^12 < 2^23*s^29 ∧ X^70 < 2^52*V^29 := by
  have vp : 0<V := by omega
  have cmp : s*(100*X^2) < 201*V := by
    linarith only [v,lo,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith)), Nat.mul_le_mul_left s
      (show 201≤X^2 by nlinarith)]
  obtain ⟨a,b⟩ := combine vp cmp (power high lo v dvd)
  rw [mul_pow,←pow_mul] at a b
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^6))
    exact a.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^35))
  exact b.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))

open Shared

theorem lower {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (big : 2^210≤x+1) (cap : y+1∣(x+1)^15) : (x+1)^99<2^52*(y+1)^29 := by
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨V,v⟩ := m
  have id : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by exact Nat.sub_eq_of_eq_add (by ring)]
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  have dv : V∣(x+1)^14 := by
    rw [v,pow_succ' (x+1) 14] at cap
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) cap
  have b := (height (by omega) lo id dv).2
  rw [v,mul_pow,show 99=29+70 by decide,pow_add,mul_left_comm (2^52)]
  exact Nat.mul_lt_mul_of_pos_left b (by positivity)

#print axioms lower
end ErdosWoods.Three.Benelux.Dividing.Fifteen
