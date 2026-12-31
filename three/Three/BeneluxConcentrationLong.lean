import Three.BeneluxConcentrationOrbit

/-!
# A second application of the multiple test

Write s−2 = p^(2e) t. Once a signed period k exceeds j, the integer
t p^(k−j+2e) is ±2 modulo q. If 8st² ≤ q the distance estimate can
be used a second time, gaining another factor of q.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Concentration
open private signed_multiple from Three.BeneluxConcentrationPeriod

variable {x y X p q e s j k t b c r : ℕ}

private theorem two_multiple (hq : q.Prime) (rp : 1<r) (period : q∣r^2-1)
    (div : q∣2*r+c) (big : 2<c) :
    ∃ b : ℕ, 0<b ∧ Nat.dist (b*q) c=2 := by
  obtain ⟨u,_,h⟩ := signed_multiple hq rp period
  rcases (show r=u*q+1 ∨ r+1=u*q by unfold Nat.dist at h;omega) with plus|minus
  · rw [plus,mul_add,mul_one,add_assoc] at div
    obtain ⟨b,db⟩ := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_mul_left q u) 2)).mpr div
    refine ⟨b,Nat.pos_of_mul_pos_left (show 0<q*b by omega),?_⟩
    rw [mul_comm,←db];unfold Nat.dist;omega
  have z : q∣2*r+2 := by
    rw [←mul_add_one,minus]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have eq : 2 ≡ c [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
    ((Nat.modEq_zero_iff_dvd.mpr z).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
  obtain ⟨b,db⟩ := (Nat.modEq_iff_dvd' big.le).mp eq
  refine ⟨b,Nat.pos_of_mul_pos_left (show 0<q*b by omega),?_⟩
  rw [mul_comm,←db];unfold Nat.dist;omega

theorem period_fourth (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 4<s) (gap : 2*p^j+(s-2)=s*X^2)
    (lt : j<k) (period : q ∣ (p^k)^2-1) (norm : s-2=(p^e)^2*t) (short : 8*s*t^2≤q) :
    X^2*q^2 < 20*p^k := by
  have tp : 0<t := Nat.pos_of_mul_pos_left (show 0<(p^e)^2*t by omega)
  have small : 8*s≤q := (Nat.le_mul_of_pos_right _ (Nat.pow_pos tp)).trans short
  have tq : t<q := by
    have := Nat.le_mul_of_pos_left t (Nat.pow_pos (Nat.pow_pos hp.pos) : 0<(p^e)^2)
    omega
  have big : 2 < (s-2)*p^(k-j) :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos))
  have d : q∣2*p^k+(s-2)*p^(k-j) := by
    rw [show 2*p^k+(s-2)*p^(k-j)=(2*p^j+(s-2))*p^(k-j) by
      rw [add_mul,mul_assoc,←pow_add,Nat.add_sub_of_le lt.le],gap,center,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _
  obtain ⟨b,bp,h⟩ := two_multiple hq (one_lt_pow₀ hp.one_lt (by omega : k≠0)) period d big
  have g := prime_cofactor_alternative hp hq pq center (by omega) gap tp bp tq (e*2+(k-j))
  rw [pow_add,pow_mul,←mul_assoc,mul_comm t,←norm,h] at g
  have ub : q^2 < 10*((s-2)*p^(k-j)+2) := by
    have bl : q<5*b*2 := g.resolve_left (by linarith only [short])
    have near : b*q ≤ (s-2)*p^(k-j)+2 := by unfold Nat.dist at h;omega
    linarith only [Nat.mul_lt_mul_of_pos_right bl hq.pos,near]
  have m : q ≤ X := by rw [center];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos)
  have sq : s≤X^2 := le_trans (show s≤X by omega) (Nat.le_self_pow (by decide) _)
  have P : 2≤p^(k-j) := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have extra : 2*X^2 ≤ (2*X^2-(s-2))*p^(k-j) := by
    have a := Nat.mul_le_mul_left (2*X^2-(s-2)) P
    omega
  have f : (s-2)*X^2+(2*X^2-(s-2))=2*p^j := by
    linarith only [congrArg (fun z => z*X^2) (show s-2+2=s by omega),
      Nat.sub_add_cancel (show s-2≤2*X^2 by omega),gap]
  have w := congrArg (fun z => z*p^(k-j)) f
  change _=2*p^j*p^(k-j) at w
  rw [mul_assoc 2 (p^j),←pow_add,Nat.add_sub_of_le lt.le] at w
  linarith only [w,extra,Nat.mul_lt_mul_of_pos_left ub (show 0<X^2 from Nat.pow_pos (by omega))]

theorem neutral_fourth (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (center : x+1=p^e*q)
    (low : 4<s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (far : 6*s≤q) (form : y+1=(x+1)*p^j)
    (cost : 8*s*(s-2)^2 ≤ q*(p^e)^4) :
    let r := orderOf ((p : ZMod q)^2)
    (x+1)^2*q^2 < 20*p^r := by
  have lt' := (neutral_order lt same div hp hq pq center low gap far form).1
  let r := orderOf ((p : ZMod q)^2)
  have eq : 2*p^j+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [form,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun z => (x+1)*z) (show s-2+2=s by omega)]
  have xp : 1<x+1 :=
    hq.one_lt.trans_le (by rw [center];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos))
  have sq : (x+1)^2 ≤ p^j := by
    have z := Nat.mul_le_mul_right (s-2) (show 1≤(x+1)^2 from Nat.pow_pos (by omega))
    nlinarith only [z,eq,congrArg (fun u => u*(x+1)^2) (show s-2+2=s by omega)]
  have dv : (p^e)^2 ∣ p^j := by
    rw [←pow_mul]
    apply Nat.pow_dvd_pow
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (show p^e≤x+1 by
      rw [center];exact Nat.le_mul_of_pos_right _ hq.pos) _).trans sq
  have norm : (p^e)^2∣s-2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv 2)).mpr
    rw [eq,center,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨t,ht⟩ := norm
  have short : 8*s*t^2≤q := by
    rw [ht,mul_pow,←pow_mul,show 2*2=(4:ℕ) by decide,mul_comm ((p^e)^4),
      ←mul_assoc] at cost
    exact Nat.le_of_mul_le_mul_right cost (Nat.pow_pos (Nat.pow_pos hp.pos))
  have period : p^(2*r) ≡ 1 [MOD q] := by
    rw [pow_mul,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_one]
    exact pow_orderOf_eq_one _
  rw [mul_comm 2,pow_mul] at period
  have hit := (Nat.modEq_iff_dvd' (show 1≤(p^r)^2 from
    Nat.pow_pos (Nat.pow_pos hp.pos))).mp period.symm
  exact period_fourth hp hq pq center low eq lt' hit ht short

#print axioms neutral_fourth
#print axioms period_fourth
end ErdosWoods.Three.Benelux.Concentration
