import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fourth-power obstruction for the normalized multiplier

The two Sophie Germain factors are comparable. Both must exceed s, so
both must be multiples of the neutral prime, contradicting their difference.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Concentration

theorem no_fourth_sum {a b q s : ℕ} (hq : q.Prime) (sp : 0<s) (far : 4*s<q)
    (ap : 0<a) (bp : 0<b) (eq : 2*(a^4+4*b^4)=s*q^2) : False := by
  have sub : 2*a*b ≤ a^2+2*b^2 := by
    nlinarith only [sq_nonneg ((a:ℤ)-b),Nat.zero_le (b^2)]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le sub
  let w := u+4*a*b
  have w6 : w≤6*u := by
    unfold w
    nlinarith only [hu,sq_nonneg (5*(a:ℤ)-7*b),Nat.zero_le (b^2)]
  have prod : 2*u*w=s*q^2 := by
    rw [←eq]
    unfold w
    linarith only [congrArg (fun z => z^2) hu]
  have high : s<u := by
    by_contra! low
    have z := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left far (by decide : 2≠0)) sp
    have le := Nat.mul_le_mul low (w6.trans (Nat.mul_le_mul_left 6 low))
    have sp' : s^2≤s^3 := Nat.pow_le_pow_right sp (by decide)
    linarith only [z,prod,le,sp',Nat.zero_le (s^2)]
  have ww : u≤w := Nat.le_add_right _ _
  have both (t : ℕ) (lo : s<t) (div : t∣2*u*w) : q∣t := by
    by_contra n
    rw [prod] at div
    have co := (hq.coprime_iff_not_dvd.mpr n).symm.pow_right 2
    exact lo.not_ge (Nat.le_of_dvd sp (co.dvd_of_dvd_mul_right div))
  have qu := both _ high (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have qw := both _ (high.trans_le ww) (dvd_mul_left _ _)
  have d := (Nat.dvd_add_iff_right qu).mpr qw
  have g := Nat.mul_lt_mul_of_pos_right (show s<q by omega) (Nat.pow_pos hq.pos : 0<q^2)
  have q4 := Nat.pow_le_pow_right hq.pos (by decide : 3≤4)
  have qa : a<q := (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp
    (by linarith only [eq,g,q4,Nat.zero_le (a^4),Nat.zero_le (b^4)])
  have qb : b<q := (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp
    (by linarith only [eq,g,q4,Nat.zero_le (a^4),Nat.zero_le (b^4)])
  rcases hq.dvd_mul.mp d with da|db
  · rcases hq.dvd_mul.mp da with d4|d'
    · have := Nat.le_of_dvd (by decide : 0<4) d4;omega
    exact qa.not_ge (Nat.le_of_dvd ap d')
  exact qb.not_ge (Nat.le_of_dvd bp db)

theorem cofactor_fourth {p e q j s X k t : ℕ} (pp : 0<p) (hq : q.Prime)
    (center : X=p^e*q) (gap : 2*p^j+(s-2)=s*X^2) (far : 4*s<q)
    (idx : j=2*e+4*k) (tp : 0<t) (norm : s=2+8*(p^e)^2*t^4) : False := by
  have h : s-2=8*(p^e)^2*t^4 := by omega
  apply no_fourth_sum hq (by omega : 0<s) far (Nat.pow_pos pp : 0<p^k) tp
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pow_pos pp) : 0<(p^e)^2)
  rw [h,idx,pow_add,mul_comm 2 e,mul_comm 4 k,pow_mul,pow_mul,center,mul_pow] at gap
  linarith only [gap]

#print axioms cofactor_fourth
end ErdosWoods.Three.Benelux.Concentration
