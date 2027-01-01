import Match.OrbitSupport
import Match.TwoPure

/-!
# The exponent is determined by either reduced neighbour

Retain the prime support of each neighbour, including the second copy of
2 if present. The two resulting moduli independently recover the exponent
of a pure quotient. For a two-prime centre this determines the larger
partner from the smaller triple, starting at 122 bits in the centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ErdosWoods.Three

def orbitModulus (n : ℕ) : ℕ := n.gcd (Nat.lcm 4 (rad n))

theorem match_orbit_radical {x y i k w j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (high : 2^122≤x+1) :
    let M := orbitModulus (x+k)
    orderOf (w:ZMod M)=j ∧ (∀ d : ℕ, ¬M∣w^d+1) ∧ 2*j∣M.totient := by
  let M := orbitModulus (x+k)
  have sub : M∣x+k := Nat.gcd_dvd_left _ _
  have supp (r : ℕ) (hr : r.Prime) (rd : r∣x+k) : r∣M := by
    have dr : r∣rad (x+k) := Finset.dvd_prod_of_mem id (hr.mem_primeFactors rd (by omega))
    exact Nat.dvd_gcd rd (dr.trans (Nat.dvd_lcm_right _ _))
  have four (d : 4∣x+k) : 4∣M := Nat.dvd_gcd d (Nat.dvd_lcm_left _ _)
  obtain ⟨ord,rest⟩ := match_orbit_support lt same div hi hk adj v high sub supp four
  have iff (t : ℕ) : orderOf (w:ZMod M) ∣ t ↔ j∣t := by
    rw [orderOf_dvd_iff_pow_eq_one,←ord,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  exact ⟨Nat.dvd_antisymm ((iff _).mpr (dvd_refl _)) ((iff _).mp (dvd_refl _)),rest⟩

theorem match_two_orbits {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^122≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e)
    (shape : x+1=p^e*q^m) (orient : p^e≤q^m) :
    let L := orbitModulus x
    let R := orbitModulus (x+2)
    let j := orderOf (p:ZMod L)
    y+1=(x+1)*p^j ∧ orderOf (p:ZMod R)=j ∧
      2*j∣Nat.gcd L.totient R.totient ∧
      (∀ d : ℕ, ¬L∣p^d+1 ∧ ¬R∣p^d+1) ∧
      j∣Nat.gcd (x.primeFactors.lcm (fun r => r-1))
        ((x+2).primeFactors.lcm (fun r => r-1)) := by
  obtain ⟨_,_,j,v⟩ := match_two_pure lt same div (by omega) hp hq ep shape orient
  obtain ⟨left,ml,tl⟩ := match_orbit_radical (k:=0) lt same div (by decide)
    (by decide) (by decide) v high
  obtain ⟨right,mr,tr⟩ := match_orbit_radical (k:=2) lt same div (by decide)
    (by decide) (by decide) v high
  subst j
  exact ⟨v,right,Nat.dvd_gcd tl tr,fun d => ⟨ml d,mr d⟩,match_orbit_gcd lt same div high v⟩

#print axioms match_orbit_radical
#print axioms match_two_orbits
end ErdosWoods.Three
