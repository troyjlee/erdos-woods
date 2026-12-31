import Three.BeneluxConcentrationMultiple
import Mathlib.Data.Nat.ModEq

/-!
# No short signed period at the neutral prime

If p^k is ±1 at q, the comparable-divisibility test gives q² < 5 p^k.
For k ≤ j the complementary power p^(j−k) is therefore too small to
solve the resulting congruence, after removing its common p-part with
s−2. Only an exact equality could remain.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Concentration
variable {s X p q e j k r b c m T : ℕ}

private theorem signed_multiple (hq : q.Prime) (rp : 1<r) (period : q ∣ r^2-1) :
    ∃ b : ℕ, 0<b ∧ Nat.dist (b*q) r = 1 := by
  have e : r^2-1=(r-1)*(r+1) := by
    have t : r-1+1=r := by omega
    apply Nat.sub_eq_of_eq_add
    linarith only [congrArg (fun x => x*(r+1)) t]
  rw [e] at period
  rcases hq.dvd_mul.mp period with ⟨b,h⟩|⟨b,h⟩
  · refine ⟨b,Nat.pos_of_mul_pos_left (show 0<q*b by omega),?_⟩
    rw [mul_comm,←h];unfold Nat.dist;omega
  refine ⟨b,Nat.pos_of_mul_pos_left (show 0<q*b by omega),?_⟩
  rw [mul_comm,←h];unfold Nat.dist;omega

theorem period_square (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (far : 4*s≤q) (kp : 0<k) (period : q ∣ (p^k)^2-1) : q^2 < 5*p^k := by
  obtain ⟨b,bp,h⟩ := signed_multiple hq (one_lt_pow₀ hp.one_lt kp.ne') period
  have g := prime_cofactor_alternative hp hq pq center low gap
    (show 0<1 by decide) bp hq.one_lt k
  rw [one_pow,mul_one,one_mul,h,mul_one,mul_one] at g
  have f : q+1≤5*b := g.resolve_left far.not_gt
  have t : b*q ≤ p^k+1 := by unfold Nat.dist at h; omega
  linarith only [Nat.mul_le_mul_right q f,t,show 5<q by omega]

private theorem transfer (hq : q.Prime) (rp : 1<r) (period : q∣r^2-1)
    (div : q∣b*r+c) (co : q.Coprime m) (mb : m∣b) (mc : m∣c)
    (small : b+c<q*m) : b=c := by
  obtain ⟨u,_,h⟩ := signed_multiple hq rp period
  have t : r=u*q+1 ∨ r+1=u*q := by unfold Nat.dist at h; omega
  rcases t with plus|minus
  · rw [plus,mul_add,mul_one,add_assoc] at div
    have dq := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_mul_left q u) b)).mpr div
    have z := co.mul_dvd_of_dvd_of_dvd dq (dvd_add mb mc)
    by_contra ne
    exact small.not_ge (Nat.le_of_dvd (by omega) z)
  have z : q∣b*r+b := by
    rw [←mul_add_one,minus]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have e : b ≡ c [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
    ((Nat.modEq_zero_iff_dvd.mpr z).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
  have a := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨e,(Nat.modEq_zero_iff_dvd.mpr mb).trans (Nat.modEq_zero_iff_dvd.mpr mc).symm⟩
  exact a.eq_of_lt_of_lt (by omega) (by omega)

private theorem period_center (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (far : 6*s≤q) (kp : 0<k) (period : q ∣ (p^k)^2-1) (short : k≤j) :
    2*p^(j-k)=s-2 := by
  have pp := hp.pos
  have xl : 1<X := by rw [center];exact hq.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos pp))
  have x2 : X^2 ≤ p^j := by
    have z := Nat.mul_le_mul_right (s-2) (show 1≤X^2 from Nat.pow_pos (by omega))
    nlinarith only [z,gap,show s-2+2=s by omega,congrArg (fun t => t*X^2) (show s-2+2=s by omega)]
  have pg : p^(2*e)≤X^2 := by
    rw [mul_comm 2,pow_mul,center]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hq.pos) _
  have ej := (Nat.pow_le_pow_iff_right hp.one_lt).mp (pg.trans x2)
  have dv : p^(2*e) ∣ s-2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ ej) 2)).mpr
    rw [gap,center,mul_comm 2 e,pow_mul,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have big := period_square hp hq pq center low gap (by omega) kp period
  have sum : 2*p^(j-k)*p^k+(s-2)=s*p^(2*e)*q^2 := by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel short,gap,center,mul_comm 2 e,pow_mul,mul_pow,mul_assoc]
  have lim : 2*p^(j-k)<5*s*p^(2*e) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=5*p^k)
    have zz := Nat.mul_lt_mul_of_pos_left big (Nat.mul_pos (show 0<s by omega)
      (Nat.pow_pos pp : 0<p^(2*e)))
    linarith only [zz,sum,Nat.zero_le (s-2)]
  let m := min (j-k) (2*e)
  have co : q.Coprime p := hq.coprime_iff_not_dvd.mpr
    (fun d => pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm)
  apply transfer hq (one_lt_pow₀ hp.one_lt kp.ne') period _ (co.pow_right m)
    (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (min_le_left _ _)) _)
    ((Nat.pow_dvd_pow _ (min_le_right _ _)).trans dv)
  · have ml : 1≤p^m := Nat.pow_pos pp
    have t : 2*p^(j-k)<5*s*p^m := by
      unfold m
      rcases min_choice (j-k) (2*e) with h|h
      · rw [h];exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pp)
      rw [h];exact lim
    linarith only [t,Nat.mul_le_mul_right (p^m) far,Nat.le_mul_of_pos_right s ml,
      show s-2≤s by omega]
  rw [sum];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _

/-- A signed period exceeds j, and its distance from j is bounded below
using q and the multiplier alone. -/
theorem period_gap (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 4<s) (gap : 2*p^j+(s-2)=s*X^2)
    (far : 6*s≤q) (exc : ∀ i : ℕ, s≠2*(1+p^i))
    (kp : 0<k) (period : q ∣ (p^k)^2-1) :
    j<k ∧ q≤(s-2)*p^(k-j)+2 := by
  have lt : j<k := by
    by_contra! short
    have h := period_center hp hq pq center (by omega) gap far kp period short
    exact exc (j-k) (by omega)
  refine ⟨lt,?_⟩
  have d : q∣2*p^k+(s-2)*p^(k-j) := by
    rw [show 2*p^k+(s-2)*p^(k-j)=(2*p^j+(s-2))*p^(k-j) by
      rw [add_mul,mul_assoc,←pow_add,Nat.add_sub_of_le lt.le],gap,center,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _
  by_contra! small
  have t := transfer hq (one_lt_pow₀ hp.one_lt kp.ne') period d (Nat.coprime_one_right _)
    (one_dvd _) (one_dvd _) (by omega)
  have h := Nat.le_mul_of_pos_right (s-2) (Nat.pow_pos hp.pos : 0<p^(k-j))
  omega

/-- Every positive k with p^k = ±1 modulo q satisfies 2p^k > X²q. -/
theorem period_size (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 4<s) (gap : 2*p^j+(s-2)=s*X^2)
    (far : 6*s≤q) (exc : ∀ i : ℕ, s≠2*(1+p^i))
    (kp : 0<k) (period : q ∣ (p^k)^2-1) :
    X^2*q < 2*p^k := by
  obtain ⟨lt,t⟩ := period_gap hp hq pq center low gap far exc kp period
  have m : q≤X := by rw [center];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos)
  have b : s≤X^2 := le_trans (show s≤X by omega) (Nat.le_self_pow (by decide) _)
  have c : s-2+2=s := by omega
  have a := Nat.mul_le_mul_left (2*p^j) t
  rw [mul_add,mul_comm (s-2),←mul_assoc, mul_assoc 2 (p^j) (p^(k-j)),
    ←pow_add,Nat.add_sub_of_le lt.le] at a
  apply Nat.lt_of_mul_lt_mul_left (a:=s-2)
  linarith only [a,gap,congrArg (fun z => z*q) gap,congrArg (fun z => z*X^2*q) c,
    Nat.mul_le_mul_right (X^2) far,Nat.mul_le_mul_right q b,Nat.zero_le (s*X^2),
    Nat.mul_le_mul_right q (show s-2≤s by omega),show 0<s-2 by omega]

#print axioms period_square
#print axioms period_gap
#print axioms period_size
end ErdosWoods.Three.Benelux.Concentration
