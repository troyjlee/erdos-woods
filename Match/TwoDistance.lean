import Match.DistanceRows
import Match.DistanceSound

/-!
# Excluding odd multiples plus or minus odd offsets

One of the two primes must be two. The other prime is at least 256,
so an odd prime power below 2^100 has exponent at most twelve.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
namespace OddDistance

private theorem covered {t c : ℕ} (ot : Odd t) (oc : Odd c) (bound : t*c≤15) :
    sweep t c=true := by
  obtain ⟨u,tu⟩ := ot
  obtain ⟨v,cv⟩ := oc
  have tl := (Nat.le_mul_of_pos_right t (by omega : 0<c)).trans bound
  have ts : t=1 ∨ t=3 ∨ t=5 ∨ t=7 ∨ t=9 ∨ t=11 ∨ t=13 ∨ t=15 := by omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have cs : c=1 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=9 ∨ c=11 ∨ c=13 ∨ c=15 := by omega
    rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact test_1_1
    · exact test_1_3
    · exact test_1_5
    · exact test_1_7
    · exact test_1_9
    · exact test_1_11
    · exact test_1_13
    · exact test_1_15
  · have cs : c=1 ∨ c=3 ∨ c=5 := by omega
    rcases cs with rfl|rfl|rfl
    · exact test_3_1
    · exact test_3_3
    · exact test_3_5
  · have cs : c=1 ∨ c=3 := by omega
    rcases cs with rfl|rfl
    · exact test_5_1
    · exact test_5_3
  · rw [show c=1 by omega];exact test_7_1
  · rw [show c=1 by omega];exact test_9_1
  · rw [show c=1 by omega];exact test_11_1
  · rw [show c=1 by omega];exact test_13_1
  · rw [show c=1 by omega];exact test_15_1

theorem height {x y p e q m k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k) (tp : 0<t) (cp : 0<c)
    (shape : x+1=p^e*q^m) (bound : t*c≤15)
    (neighbor : q^m=t*p^k+c ∨ q^m+c=t*p^k) (big : 256≤max p q) :
    x+1<2^100 ∧ p^k≤x+1 ∧ q^m≤x+1 := by
  have cl := (Nat.le_mul_of_pos_left c tp).trans bound
  have width : 2*c≤p^k := by
    by_contra! ne
    have pu := Nat.le_self_pow kp.ne' p
    have qu := Nat.le_self_pow mp.ne' q
    have u := Nat.mul_le_mul_left t ne.le
    rw [show t*(2*c)=2*(t*c) by ring] at u
    omega
  have u := (match_two_near_sharp lt same div hp hq ep mp kp tp cp shape width neighbor).1
  have a : t*c^2+(c-1)≤256 := by
    have l := Nat.mul_le_mul bound cl
    rw [mul_assoc,←sq] at l
    omega
  refine ⟨?_,?_,?_⟩
  · apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    exact u.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)).trans
      (by decide : (2:ℕ)^158*256^5≤(2^100)^2))
  · have l := Nat.le_mul_of_pos_left (p^k) tp
    exact (by omega : p^k≤2*q^m).trans ((Nat.mul_le_mul_right _
      (hp.two_le.trans (Nat.le_self_pow ep.ne' p))).trans_eq shape.symm)
  rw [shape];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos)

end OddDistance
open OddDistance

theorem match_two_odd_distance {x y p e q m k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k) (ot : Odd t) (oc : Odd c)
    (shape : x+1=p^e*q^m) (neighbor : q^m=t*p^k+c ∨ q^m+c=t*p^k) :
    15<t*c := by
  by_contra! bound
  have ok := covered ot oc bound
  have tp : 0<t := by obtain ⟨u,h⟩ := ot;omega
  have cp : 0<c := by obtain ⟨u,h⟩ := oc;omega
  have parity : (p=2 ∧ q≠2) ∨ (q=2 ∧ p≠2) := by
    by_cases a : p=2
    · refine .inl ⟨a,?_⟩
      intro b
      subst p q
      have dl := dvd_mul_of_dvd_right (dvd_pow_self 2 kp.ne') t
      have dr := dvd_pow_self 2 mp.ne'
      obtain ⟨u,hu⟩ := oc
      omega
    refine .inr ⟨?_,a⟩
    by_contra b
    obtain ⟨u,hu⟩ := (show Odd (t*p^k) from ot.mul (hp.odd_of_ne_two a).pow)
    obtain ⟨v,hv⟩ := (show Odd (q^m) from (hq.odd_of_ne_two b).pow)
    obtain ⟨w,hw⟩ := oc
    omega
  have ne : p≠q := by omega
  have big := match_two_large_prime lt same div hp hq ne ep mp shape
  obtain ⟨high,pl,ql⟩ := OddDistance.height lt same div hp hq ep mp kp tp cp shape bound neighbor big
  have pk := ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left hp.two_le k).trans_lt (pl.trans_lt high))).le
  have qm := ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left hq.two_le m).trans_lt (ql.trans_lt high))).le
  obtain ⟨large,w⟩ := match_remainder lt same div hp hq ne ep mp shape
  have good : x+1≠4304 := not_4304 lt same div
  rcases parity with ⟨rfl,_⟩|⟨rfl,a⟩
  · have qbig := (show 256≤q by omega).trans (Nat.le_self_pow mp.ne' q)
    apply forward_clear _ large high good qbig ep shape w
    have h := (pick ok kp pk).1
    rcases neighbor with eq|eq
    · rw [eq];exact h.1
    rw [show q^m=t*2^k-c by omega];exact h.2
  have two := Nat.le_self_pow mp.ne' 2
  apply reverse_clear _ tp two (by omega) (hp.odd_of_ne_two a) kp (pl.trans_lt high)
    ep shape large high good w
  have h := (pick ok mp qm).2
  rcases neighbor with eq|eq
  · rw [show t*p^k=2^m-c by omega];exact h.2
  rw [←eq];exact h.1

#print axioms match_two_odd_distance
end ErdosWoods.Three
