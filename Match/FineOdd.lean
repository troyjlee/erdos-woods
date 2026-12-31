import Match.FineGap

/-! # The endpoint quotients require a prime larger than three

Otherwise coprimality forces one quotient to be a power of two and the
other a power of three. The two-adic and three-adic congruences then make
both quotients squares, contradicting the two endpoint support test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three
open Benelux Benelux.Shared

namespace FinePair

private theorem square_power {p n m : ℕ} (h : p^n ≡ 1 [MOD m])
    (half : p^2 ≡ 1 [MOD m]) (ne : ¬p ≡ 1 [MOD m]) : ∃ u : ℕ, p^n = u^2 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨p^k, by rw [hk,pow_add,pow_two]⟩
  exfalso
  rw [hk,pow_succ,pow_mul] at h
  have g := (half.pow k).mul_right p
  rw [one_pow,one_mul] at g
  exact ne (g.symm.trans h)

private theorem pure {x y i j A B : ℕ} (hx : 1<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (ij : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (left : y+i=(x+i)*A) (right : y+j=(x+j)*B)
    (even : 2∣x+i) (three : 3∣x+j)
    (da : 2∣A) (a : A=2^A.primeFactorsList.length)
    (b : B=3^B.primeFactorsList.length) :
    (∃ u : ℕ, A=u^2) ∧ (∃ v : ℕ, B=v^2) := by
  have f : 4∣y+i := left.symm ▸ Nat.mul_dvd_mul even da
  have t : 3∣y+j := right.symm ▸ dvd_mul_of_dvd_left three B
  have e : ¬4∣x+j := fun d => (show ¬4∣y+j by omega)
    (right.symm ▸ dvd_mul_of_dvd_left d B)
  have mod8 := Benelux.triple_mod_eight (by omega) (by omega) same
  have aligned : x%8=y%8 := by omega
  have first : A ≡ 1 [MOD 3] := by
    have m : (x+i)*A ≡ (x+i)*1 [MOD 3] := by rw [←left,mul_one];unfold Nat.ModEq;omega
    apply Nat.ModEq.cancel_left_of_coprime _ m
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one
  have last : B ≡ 1 [MOD 4] := by
    have eq : (x+j)*B ≡ (x+j)*1 [MOD 8] := by rw [←right,mul_one];unfold Nat.ModEq;omega
    have v : x+j=2*((x+j)/2) := by omega
    rw [v,mul_assoc,mul_assoc] at eq
    have u : ((x+j)/2)*B ≡ ((x+j)/2)*1 [MOD 4] :=
      Nat.ModEq.mul_left_cancel' (by decide : 2≠0) eq
    apply Nat.ModEq.cancel_left_of_coprime _ u
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣(x+j)/2)).pow_left 2).gcd_eq_one
  constructor
  · rw [a] at first ⊢
    exact square_power first (by decide) (by decide)
  rw [b] at last ⊢
  exact square_power last (by decide) (by decide)

theorem large_quotient {x y s U W : ℕ} (hx : 1<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (r : y+2=(x+2)*W) (eq : 2*(y-x)=x*(x+1)*(x+2)*s) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p∣U*W := by
  obtain ⟨up,wp,cp,_⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  by_contra! small
  have bases (p : ℕ) (pr : p.Prime) (d : p∣U*W) : p=2 ∨ p=3 := by
    have lo := pr.two_le
    have hi : p<5 := by by_contra! m; exact small p pr m d
    have q : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pr
    omega
  obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  obtain ⟨q,hq,dw⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  have pu := bases p hp (dvd_mul_of_dvd_left du W)
  have qw := bases q hq (dvd_mul_of_dvd_right dw U)
  have dis (d : ℕ) (pr : d.Prime) (a : d ∣ U) (b : d ∣ W) : False := by
    have t := Nat.dvd_gcd a b
    rw [cp.gcd_eq_one] at t
    exact pr.ne_one (Nat.eq_one_of_dvd_one t)
  have ne : p ≠ q := by rintro e; exact dis p hp du (e.symm ▸ dw)
  have u : U = p^U.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    have t := bases d hd (dvd_mul_of_dvd_left dvd W)
    have m : d ≠ q := fun e => dis d hd dvd (e.symm ▸ dw)
    omega
  have w : W = q^W.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    have t := bases d hd (dvd_mul_of_dvd_right dvd U)
    have m : d ≠ p := fun e => dis d hd (e.symm ▸ du) dvd
    omega
  have px : p ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
    (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right du _) (by omega)))
  have qx : q ∣ x+2 := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
    (hq.mem_primeFactors (show q ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right dw _) (by omega)))
  apply endpoint_no_squares hx lt same
  rcases pu with rfl|rfl
  · have : q=3 := by omega
    subst q
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := pure (i:=0) (j:=2) hx lt same (by decide) l r px qx du u w
    exact ⟨a,b,by rw [l,ha],by rw [r,hb]⟩
  have : q=2 := by omega
  subst q
  obtain ⟨⟨b,hb⟩,⟨a,ha⟩⟩ := pure (i:=2) (j:=0) hx lt same (by decide) r l qx px dw w u
  exact ⟨a,b,by rw [l,ha],by rw [r,hb]⟩

#print axioms large_quotient
end FinePair
end ErdosWoods.Three
