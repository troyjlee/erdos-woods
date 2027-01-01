import Match.PrimePure
import Match.SmallGapCheck
import Match.TwoUnique

/-! # Prime-power quotients and two-prime centers -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three

theorem match_prime_gap {x y p j s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    (x+1<2^200 → 2^23≤s) ∧ (x+1<2^307 → 2^18≤s) ∧
    3*2^72≤y ∧ 5^11*(x+2)≤y :=
  PrimeGap.bounds lt same div hp v gap (SmallGap.checked hp)

theorem match_prime_neutral {x y p j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j) :
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 :=
  PrimeGap.neutral lt same div hp v (SmallGap.checked hp)

/-- There is no primality hypothesis on q and no lower bound on X. -/
theorem match_prime_cofactor {x y p j e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j)
    (shape : x+1=p^e*q^m) : m=1 :=
  PrimeGap.exponent_one lt same div hp v shape (SmallGap.checked hp)

theorem match_two_40 {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^40≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q) :
    m=1 ∧ p^e<q ∧ (x+1)^4<2^59*q^5 ∧ 2^20<q ∧ ∃ j : ℕ, y+1=(x+1)*p^j :=
  PrimeGap.pure lt same div high hp hq ep mp shape orient
    (fun _ pr => SmallGap.checked pr)

theorem match_two_unique_40 {x y z p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (high : 2^40≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) : y=z := by
  suffices aux : ∀ a b c d : ℕ, a.Prime → c.Prime → 0<b → 0<d →
      x+1=a^b*c^d → a≤c → y=z by
    rcases le_total p q with h|h
    · exact aux p e q m hp hq ep mp shape h
    exact aux q m p e hq hp mp ep (shape.trans (mul_comm _ _)) h
  intro a b c d ha hc hb hd sh le
  obtain ⟨_,_,_,_,j,f⟩ := match_two_40 lt same div high ha hc hb hd sh le
  obtain ⟨_,_,_,_,k,g⟩ := match_two_40 lt' same' div' high ha hc hb hd sh le
  rcases le_total j k with h|h
  · exact match_incomparable lt same div lt' same' div' (by omega) f g (Nat.pow_dvd_pow a h)
  exact (match_incomparable lt' same' div' lt same div (by omega) g f (Nat.pow_dvd_pow a h)).symm

#print axioms match_prime_gap
#print axioms match_prime_neutral
#print axioms match_prime_cofactor
#print axioms match_two_40
#print axioms match_two_unique_40
end ErdosWoods.Three
