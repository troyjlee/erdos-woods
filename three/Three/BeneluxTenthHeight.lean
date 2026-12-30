import Three.BeneluxTenthRatio
import Three.BeneluxCenterNine

/-!
# A lower bound for the size of a tenth-power multiple

The reduced numerator r exceeds s/2 while its denominator satisfies
d⁹ ≤ V. Raising rV = d(s−2)⁴ to the ninth power then bounds V⁸
by 512 s²⁷. Consequently Y grows at least as fast as X^(73/19).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

theorem power {X V s : ℕ} (high : 1000≤X) (lo : 1024≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^9) :
    V^8 < 512*s^27 := by
  obtain ⟨r,d,_,dp,_,e,_,dv,_,low⟩ := ratio high lo v dvd
  have sp : 0<s := by omega
  have vp : 0<V := by omega
  have cmp : s*V < 2*(d*s^4) := by
    calc
      _ < 2*r*V := Nat.mul_lt_mul_of_pos_right (by omega) vp
      _ = 2*(d*(s-2)^4) := by rw [mul_assoc,e]
      _ ≤ _ := by gcongr; omega
  have bound := Nat.pow_lt_pow_left cmp (by decide : 9≠0)
  simp only [mul_pow,←pow_mul] at bound
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^9*V))
  calc
    _ = s^9 * V^9 := by ring
    _ < 2^9*(d^9*s^36) := bound
    _ ≤ 2^9*(V*s^36) := by gcongr; exact Nat.le_of_dvd vp dv
    _ = _ := by ring

private theorem combine {U V s c : ℕ} (vp : 0<V)
    (cmp : s*U < c*V) (p : V^8 < 512*s^27) :
    U^8 < 512*c^8*s^19 ∧ U^27 < 512*c^27*V^19 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^8))
    calc
      _ = (s*U)^8 := by rw [mul_pow]
      _ < (c*V)^8 := Nat.pow_lt_pow_left cmp (by decide)
      _ ≤ c^8*(512*s^27) := by rw [mul_pow];gcongr
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^27))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (V^8))
  calc
    _ = V^8*(s*U)^27 := by rw [mul_pow]
    _ < V^8*(c*V)^27 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left cmp (by decide)) (by positivity)
    _ ≤ (512*s^27)*(c*V)^27 := by gcongr
    _ = _ := by ring

theorem height {X V s : ℕ} (high : 1000≤X) (lo : 1024≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^9) :
    X^16 < 2^18*s^19 ∧ X^54 < 2^37*V^19 := by
  have vp : 0<V := by omega
  have cmp : s*(100*X^2) < 201*V := by
    linarith only [v,lo,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith)), Nat.mul_le_mul_left s
      (show 201≤X^2 by nlinarith)]
  obtain ⟨a,b⟩ := combine vp cmp (power high lo v dvd)
  rw [mul_pow,←pow_mul] at a b
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^8))
    exact a.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^27))
  exact b.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))

open Shared

theorem center_lower {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1∣(x+1)^10) :
    (x+1)^16 < 2^18*s^19 ∧ (x+1)^73 < 2^37*(y+1)^19 := by
  have big := dividing_start hx lt same l m r
  obtain ⟨s',low,e⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lo : 1024≤s := by
    have : s=s' := Nat.eq_of_mul_eq_mul_left (by positivity) (gap.symm.trans e)
    omega
  obtain ⟨V,v⟩ := m
  have id : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by exact Nat.sub_eq_of_eq_add (by ring)]
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  have dv : V∣(x+1)^9 := by
    rw [v,pow_succ' (x+1) 9] at cap
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) cap
  obtain ⟨a,b⟩ := height (by omega) lo id dv
  refine ⟨a,?_⟩
  rw [v,mul_pow,show 73=19+54 by decide,pow_add,mul_left_comm (2^37)]
  exact Nat.mul_lt_mul_of_pos_left b (by positivity)

#print axioms center_lower
end ErdosWoods.Three.Benelux.Dividing.Tenth
