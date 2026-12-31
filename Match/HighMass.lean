import Match.Ten
import Match.HighLong
import Three.BeneluxHighSigns
import Three.BeneluxHighParity

/-!
# The part of the center with at least tenfold growth

P contains the prime powers in X at the selected primes. E records only
the exponents of Y beyond ten times their corresponding exponents in X.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2300
namespace ErdosWoods.Three
open Benelux Benelux.Shared
variable {x y : ℕ}

private theorem xpos (lt : x<y) (div : ∀ i<3, x+i∣y+i) : 0<x := by
  have l : x∣y := div 0 (by decide)
  by_contra! hx
  rw [show x=0 by omega,zero_dvd_iff] at l
  omega

theorem match_high_split (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let P := highPart X Y
    let E := tenExcess X Y
    let L := X/P
    let W := Y/(X*P^9*E)
    3≤P ∧ (2∣P → 8∣P) ∧ P*L=X ∧ P.Coprime L ∧
    E.primeFactors ⊆ P.primeFactors ∧ (X*P^9*E)*W=Y ∧ W.Coprime P ∧
    E.Coprime L ∧ W∣L^9 ∧
    ∀ p : ℕ, p.Prime → p∣L → W.factorization p < 9*L.factorization p := by
  have hx := xpos lt div
  have m := div 1 (by decide)
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  obtain ⟨lo,even⟩ := highPart_parity hx (by omega) same m
    (highPart_gt_one xp (match_ratio_at_least_ten lt same div))
  exact ⟨lo,even,Nat.mul_div_cancel' (highPart_dvd _ _),highPart_coprime xp _,
    tenExcess_support xp yp (same 1 (by decide)).symm.subset,highPart_split_of_dvd xp yp m⟩

theorem high_data (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let E := tenExcess X Y
    ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*X*(x+2)*s ∧ highPart X Y^2∣s-2 ∧
      X^4 ≤ 9*E^2*s^7 ∧ (X^73<2^37*Y^19*E^8 ∨ High.Small X Y E) := by
  have hx := xpos lt div
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have start := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨V,v⟩ := m
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have fresh : ¬V∣(x+1)^8 := by
    intro h
    apply match_no_center_nine lt same div
    rw [v,pow_succ' (x+1) 8]
    exact Nat.mul_dvd_mul (dvd_refl _) h
  refine ⟨s,lo,gap,?_,High.alternatives (by omega) vp v rfl fresh lo form⟩
  exact highPart_square (by omega) (by omega) (div 1 (by decide))
    (by rw [v,Nat.mul_div_cancel_left _ (by omega)];exact form)

/-- Two ranges for the amount above the tenth power.
The first alternative is strongest for small excess. -/
theorem match_high_mass (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let P := highPart X Y
    let E := tenExcess X Y
    X^8 < 2^1080*E^13 ∧
      (X < 2^47*E^2 ∨ (X^5 < 2^70*E^16 ∧ P^8 < 8*X^2)) := by
  obtain ⟨s,_,gap,_,arith,cases⟩ := high_data lt same div
  have ep := tenExcess_pos (X:=x+1) (by omega : 0<y+1)
  have cap := tenExcess_cap (x+1) (y+1)
  refine ⟨high_long_eight lt same div cap ep gap arith,?_⟩
  rcases cases with hi|⟨C,h,n,k,R,cp,np,kp,rp,u,v,w,z,a,_,p⟩
  · exact Or.inl (high_cost lt same div cap ep hi)
  · exact Or.inr ⟨high_small ep cp np kp rp u v w z a,p⟩

theorem match_high_rational {a b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (bp : 0<b)
    (cap : (y+1)^b∣(x+1)^(10*b+a)) :
    let X := x+1
    let P := highPart X (y+1)
    X^(8*b)<2^(1080*b)*P^(13*a) ∧
    (2^720≤X → X^b<P^(2*a)) := by
  let P := highPart (x+1) (y+1)
  let E := tenExcess (x+1) (y+1)
  have pp : 0<P := highPart_pos _ _
  have lo := (match_high_mass lt same div).1
  have bound : E^b≤P^a := Nat.le_of_dvd (by positivity)
    (tenExcess_le (by omega) (by omega) cap)
  have exp : (x+1)^(8*b)<2^(1080*b)*P^(13*a) := by
    calc
      _ < (2^1080*E^13)^b := by
        rw [pow_mul];exact Nat.pow_lt_pow_left lo bp.ne'
      _ = 2^(1080*b)*(E^b)^13 := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm 13]
      _ ≤ 2^(1080*b)*(P^a)^13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
      _ = _ := by rw [←pow_mul,mul_comm a]
  refine ⟨exp,?_⟩
  intro high
  have small : 2^2160≤(x+1)^3 := by
    rw [show 2160=720*3 by decide,pow_mul]
    exact Nat.pow_le_pow_left high _
  have up : (x+1)<E^2 := by
    by_contra! bad
    have h := Nat.pow_lt_pow_left lo (by decide : 2≠0)
    have upper : (2^1080*E^13)^2 ≤ ((x+1)^8)^2 := by
      calc
        _ = 2^2160*(E^2)^13 := by ring
        _ ≤ (x+1)^3*(x+1)^13 := Nat.mul_le_mul small (Nat.pow_le_pow_left bad _)
        _ = _ := by ring
    exact h.not_ge upper
  calc
    _ < (E^2)^b := Nat.pow_lt_pow_left up bp.ne'
    _ = (E^b)^2 := by rw [←pow_mul,←pow_mul,mul_comm 2]
    _ ≤ (P^a)^2 := Nat.pow_le_pow_left bound _
    _ = _ := by rw [←pow_mul,mul_comm a]

#print axioms match_high_split
#print axioms match_high_mass
#print axioms match_high_rational
end ErdosWoods.Three
