import Three.BeneluxFourteenRatio
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound

/-!
# Growth when the larger center divides the smaller center's fourteenth power

From rV = d(s−2)⁶, d¹³ ∣ V and s < 2r, obtain V¹² < 8192s⁶⁵.
Using 100sX² < 201V gives X¹⁸³ < 2⁷⁹Y⁵³.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Fourteen

theorem power {X V s : ℕ} (high : 1000≤X) (lo : 16384≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^13) :
    V^12 < 8192*s^65 := by
  obtain ⟨r,d,_,dp,_,e,_,dv,_,low⟩ := ratio high lo v dvd
  have sp : 0<s := by omega
  have vp : 0<V := by omega
  have cmp : s*V < 2*(d*s^6) := by
    calc
      _ < 2*r*V := Nat.mul_lt_mul_of_pos_right (by omega) vp
      _ = 2*(d*(s-2)^6) := by rw [mul_assoc,e]
      _ ≤ _ := by gcongr; omega
  have bound := Nat.pow_lt_pow_left cmp (by decide : 13≠0)
  simp only [mul_pow,←pow_mul] at bound
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^13*V))
  calc
    _ = s^13 * V^13 := by ring
    _ < 2^13*(d^13*s^78) := bound
    _ ≤ 2^13*(V*s^78) := by gcongr; exact Nat.le_of_dvd vp dv
    _ = _ := by ring

private theorem combine {U V s c : ℕ} (vp : 0<V)
    (cmp : s*U < c*V) (p : V^12 < 8192*s^65) :
    U^12 < 8192*c^12*s^53 ∧ U^65 < 8192*c^65*V^53 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^12))
    calc
      _ = (s*U)^12 := by rw [mul_pow]
      _ < (c*V)^12 := Nat.pow_lt_pow_left cmp (by decide)
      _ ≤ c^12*(8192*s^65) := by rw [mul_pow];gcongr
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s^65))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (V^12))
  calc
    _ = V^12*(s*U)^65 := by rw [mul_pow]
    _ < V^12*(c*V)^65 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left cmp (by decide)) (by positivity)
    _ ≤ (8192*s^65)*(c*V)^65 := by gcongr
    _ = _ := by ring

theorem height {X V s : ℕ} (high : 1000≤X) (lo : 16384≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^13) :
    X^24 < 2^26*s^53 ∧ X^130 < 2^79*V^53 := by
  have vp : 0<V := by omega
  have cmp : s*(100*X^2) < 201*V := by
    linarith only [v,lo,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith)), Nat.mul_le_mul_left s
      (show 201≤X^2 by nlinarith)]
  obtain ⟨a,b⟩ := combine vp cmp (power high lo v dvd)
  rw [mul_pow,←pow_mul] at a b
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^12))
    exact a.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^65))
  exact b.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))

private theorem multiplier {X V s : ℕ} (high : 2^64≤X) (lo : 1155≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^13) : 16384≤s := by
  by_contra! small
  let t := s-2
  have te : t+2=s := by unfold t;omega
  have form : 2*V+t=s*X^2 := by
    linarith only [v,te,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith))]
  have dt : V.gcd (X^2) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have d2 : V^2 ∣ t^13 := by
    have f : V^2 ∣ (X^2)^13 := by rw [←pow_mul,mul_comm 2, pow_mul];exact pow_dvd_pow_of_dvd dvd 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 2≤13)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 13)
  have a : X^2≤V := by
    have p : 1≤X^2 := by nlinarith
    linarith only [v,Nat.mul_le_mul_right (X^2-1) (show 2≤s by omega),Nat.sub_add_cancel p]
  have z := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left high 2).trans a) 2).trans
    ((Nat.le_of_dvd (show 0<t^13 by exact Nat.pow_pos (by omega)) d2).trans
      (Nat.pow_le_pow_left (show t≤16384 by omega) 13))
  exact (by decide : ¬ (((2:ℕ)^64)^2)^2≤16384^13) z

open Shared

theorem lower {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (big : 2^64≤x+1) (cap : y+1∣(x+1)^14) : (x+1)^183<2^79*(y+1)^53 := by
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨V,v⟩ := m
  have id : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by exact Nat.sub_eq_of_eq_add (by ring)]
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  have dv : V∣(x+1)^13 := by
    rw [v,pow_succ' (x+1) 13] at cap
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) cap
  have b := (height (by omega) (multiplier big lo id dv) id dv).2
  rw [v,mul_pow,show 183=53+130 by decide,pow_add,mul_left_comm (2^79)]
  exact Nat.mul_lt_mul_of_pos_left b (by positivity)

#print axioms lower
end ErdosWoods.Three.Benelux.Dividing.Fourteen
