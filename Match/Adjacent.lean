import Match.AdjacentCover
import Match.AdjacentOdd
import Match.AdjacentNecessary
import Match.TwoNearSharp

/-!
# Exclusion of the two-prime centers with adjacent powers

The center is even. The odd power adjacent to the power of two is
either prime or nine. In both orientations the height bound places
the entire factorization inside the kernel-checked table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three
open Adjacent

private theorem impossible_row {x y r u w : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : x+1<2^79) (hr : r.Prime)
    (up : 0<u) (wp : 0<w) (ne : r≠2) (sh : x+1=2^u*r^w)
    (ok : check r u w=true) : False := by
  obtain ⟨a,b,_,ub,lb,per,large,jump⟩ := adjacent_necessary lt same div hr up sh ne wp
  rw [sh] at ub lb per high
  exact Adjacent.clear ok (lt_of_le_of_ne hr.two_le ne.symm) (by omega) high ub lb per jump

theorem match_two_no_neighbors {x y p e q m k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k)
    (shape : x+1=p^e*q^m) (neighbor : q^m=p^k+1 ∨ q^m+1=p^k) : False := by
  obtain ⟨high,cap⟩ := match_two_neighbors_sharp lt same div hp hq ep mp kp shape neighbor
  have mh : m≤79 := by
    have a := (Nat.pow_le_pow_left hq.two_le m).trans (Nat.le_mul_of_pos_left (q^m)
      (Nat.pow_pos hp.pos : 0<p^e))
    rw [←shape] at a
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (a.trans_lt high)).le
  by_cases p2 : p=2
  · subst p
    have ne : q≠2 := by
      intro h
      subst q
      have l := dvd_pow_self 2 kp.ne'
      have r := dvd_pow_self 2 mp.ne'
      omega
    apply impossible_row lt same div high hq ep mp ne shape
    rcases adjacent_odd hq ne mp kp neighbor with h|⟨rfl,rfl,rfl⟩
    · subst m
      rw [pow_one] at neighbor
      have pair := (ordinary kp (by omega) ep (by omega)).1
      rcases neighbor with e|e
      · rw [e];exact pair.1
      rw [show q=2^k-1 by omega]
      exact pair.2
    exact (exception ep (by omega)).1
  have q2 : q=2 := by
    by_contra ne
    obtain ⟨a,ha⟩ := (show Odd (p^k) from (hp.odd_of_ne_two p2).pow)
    obtain ⟨b,hb⟩ := (show Odd (q^m) from (hq.odd_of_ne_two ne).pow)
    omega
  subst q
  apply impossible_row lt same div high hp mp ep p2 (shape.trans (mul_comm _ _))
  have rev : p^k=2^m+1 ∨ p^k+1=2^m := by omega
  rcases adjacent_odd hp p2 kp mp rev with h|⟨rfl,rfl,rfl⟩
  · subst k
    rw [pow_one] at rev
    have pair := (ordinary mp mh ep (by omega)).2
    rcases rev with e|e
    · rw [e];exact pair.1
    rw [show p=2^m-1 by omega]
    exact pair.2
  exact (exception ep (by omega)).2

#print axioms match_two_no_neighbors
end ErdosWoods.Three
