import Three.BeneluxConcentrationPeriod
import Three.BeneluxRecipPower

/-!
# Application to a center with one neutral prime

The exceptional multiplier in the period test is excluded by the
supported Pell equation. Thus the first j+1 powers of p² are distinct
at the neutral prime. The actual period has the stronger size bound
2p^k > (x+1)²q.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Concentration
variable {x y p q e s j k : ℕ}

/-- This accepts the data supplied by the large two-prime reduction.
Only q ≥ 6s is needed in the separation hypothesis. -/
theorem neutral_period (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (center : x+1=p^e*q)
    (low : 4<s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (far : 6*s≤q) (form : y+1=(x+1)*p^j)
    (kp : 0<k) (period : p^(2*k) ≡ 1 [MOD q]) :
    j<k ∧ q≤(s-2)*p^(k-j)+2 ∧ (x+1)^2*q < 2*p^k := by
  have m : q ≤ x+1 := by rw [center];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos)
  have exc := Shared.centre_not_power (by omega : 1<x) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide)) gap hp
  have eq : 2*p^j+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [form,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun z => (x+1)*z) (show s-2+2=s by omega)]
  rw [mul_comm 2,pow_mul] at period
  have hit := (Nat.modEq_iff_dvd' (show 1≤(p^k)^2 from
    Nat.pow_pos (Nat.pow_pos hp.pos))).mp period.symm
  obtain ⟨a,b⟩ := period_gap hp hq pq center low eq far exc kp hit
  exact ⟨a,b,period_size hp hq pq center low eq far exc kp hit⟩

theorem neutral_order (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (center : x+1=p^e*q)
    (low : 4<s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (far : 6*s≤q) (form : y+1=(x+1)*p^j) :
    let r := orderOf ((p : ZMod q)^2)
    j<r ∧ q≤(s-2)*p^(r-j)+2 ∧ (x+1)^2*q < 2*p^r := by
  let : Fact q.Prime := ⟨hq⟩
  let r := orderOf ((p : ZMod q)^2)
  have n : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm
  have pos : 0<r :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one
      (ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 n))) (by have := hq.one_lt; omega)
  apply neutral_period lt same div hp hq pq center low gap far form pos
  rw [pow_mul,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_one]
  exact pow_orderOf_eq_one _

theorem neutral_injective {n : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (center : x+1=p^e*q)
    (low : 4<s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (far : 6*s≤q) (form : y+1=(x+1)*p^j) (short : (s-2)*p^n+2<q) :
    Set.InjOn (fun i : ℕ => ((p:ZMod q)^2)^i) (Set.Iic (j+n)) := by
  obtain ⟨_,limit,_⟩ := neutral_order lt same div hp hq pq center low gap far form
  apply pow_injOn_Iio_orderOf.mono
  intro i hi
  change i≤j+n at hi
  change i<orderOf ((p:ZMod q)^2)
  by_contra! h
  have le : orderOf ((p:ZMod q)^2)-j ≤ n := by omega
  exact short.not_ge (limit.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos le)) _))

#print axioms neutral_injective
#print axioms neutral_period
#print axioms neutral_order
end ErdosWoods.Three.Benelux.Concentration
