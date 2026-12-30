import Three.BeneluxRegularJumps

/-! # Applying the endpoint jumps to coprime complementary factors -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular
open Shared

theorem coprime_jumps {x y V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x ∣ y) (right : x+2 ∣ y+2)
    (mid : y+1=(x+1)*V) (cap : (x+1)^9=(y+1)*B) (cop : V.Coprime B)
    (gap : x*(x+1)*(x+2) ∣ y-x) :
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16) := by
  have high := dividing_start hx lt same left ⟨V,mid⟩ right
  have prod : V*B=(x+1)^8 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    rw [←mul_assoc,←mid,←cap,pow_succ' (x+1) 8]
  obtain ⟨R,er⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) prod
  obtain ⟨S,es⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm _ _).trans prod)
  rw [er,es,←mul_pow] at prod
  have ex := ((Nat.pow_left_inj (by decide : 8≠0)).mp prod).symm
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  have bp : 1<B := by
    have z : 0<B := Nat.pos_of_mul_pos_left (cap ▸ (by positivity : 0<(x+1)^9))
    by_contra! h
    have ne := centre_ne hx lt same (m:=9) (n:=1) (.inr (by decide))
    exact ne (by rwa [show B=1 by omega,mul_one,←pow_one (y+1)] at cap)
  have hr : 1<R := by
    by_contra! h
    have := Nat.pow_le_pow_left h 8
    rw [←er,one_pow] at this
    omega
  have hs : 1<S := by
    by_contra! h
    have := Nat.pow_le_pow_left h 8
    rw [←es,one_pow] at this
    omega
  rw [er,es] at cop
  obtain ⟨s,h⟩ := gap
  exact jumps (by omega) lt left right hr hs
    (Nat.Coprime.of_dvd (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide)) cop)
    ex (by rwa [←er]) h

/-- Both endpoints have a valuation increase by a factor exceeding
eight, and one has an increase by a factor exceeding sixteen. -/
theorem coprime_factors {x y V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x ∣ y) (right : x+2 ∣ y+2)
    (mid : y+1=(x+1)*V) (cap : (x+1)^9=(y+1)*B) (cop : V.Coprime B)
    (gap : x*(x+1)*(x+2) ∣ y-x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ x+2 ∧
      8*x.factorization p < y.factorization p ∧
      8*(x+2).factorization q < (y+2).factorization q ∧
      (16*x.factorization p < y.factorization p ∨
       16*(x+2).factorization q < (y+2).factorization q) := by
  obtain ⟨a,b,c⟩ := coprime_jumps hx lt same left right mid cap cop gap
  rcases not_and_or.mp c with h|h
  · obtain ⟨p,hp,px,u⟩ := high_factor hx (by omega) (same 0 (by decide)) h
    obtain ⟨q,hq,qx,v⟩ := high_factor (by omega) (by omega) (same 2 (by decide)) b
    change 16*x.factorization p < y.factorization p at u
    exact ⟨p,q,hp,hq,px,qx,by omega,v,.inl u⟩
  obtain ⟨p,hp,px,u⟩ := high_factor hx (by omega) (same 0 (by decide)) a
  obtain ⟨q,hq,qx,v⟩ := high_factor (by omega) (by omega) (same 2 (by decide)) h
  exact ⟨p,q,hp,hq,px,qx,u,by omega,.inr v⟩

#print axioms coprime_jumps
#print axioms coprime_factors
end ErdosWoods.Three.Benelux.Regular
