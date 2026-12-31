import Match.ConcentrationFar
import Three.BeneluxConcentratedOrderPower

/-! # A second prime above ten, and exclusions for a prime-power quotient -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
open Benelux Benelux.Shared

theorem SinglePrime.other {x y p : ℕ}
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors) (pr : p.Prime)
    (ne : let E := tenExcess (x+1) (y+1); E/p^(E.factorization p)≠1) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧
      10*(x+1).factorization q < (y+1).factorization q := by
  let E := tenExcess (x+1) (y+1)
  let D := p^(E.factorization p)
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  have d : D∣E := (pr.pow_dvd_iff_le_factorization ep.ne').mpr le_rfl
  change E/D≠1 at ne
  obtain ⟨q,hq,u⟩ := Nat.exists_prime_and_dvd ne
  have qn : q≠p := by
    rintro rfl
    have fp : 0<E/D := Nat.div_pos (Nat.le_of_dvd ep d) (Nat.pow_pos hq.pos)
    have l := hq.factorization_pos_of_dvd fp.ne' u
    rw [Nat.factorization_div d,Finsupp.tsub_apply] at l
    unfold D at l
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one] at l
    omega
  have qe := u.trans (Nat.div_dvd_of_dvd d)
  have qx := (Nat.dvd_of_mem_primeFactors (tenExcess_support xp yp (same 1 (by decide)).symm.subset
    (hq.mem_primeFactors qe ep.ne'))).trans (highPart_dvd _ _)
  have g := hq.factorization_pos_of_dvd ep.ne' qe
  unfold E at g
  rw [tenExcess_factorization xp yp] at g
  exact ⟨q,hq,qn,qx,by omega⟩

theorem match_concentration_away {x y p r a b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (dx : p∣x+1) (bp : 0<b)
    (small : (max a b)^20≤x+1) (high : (x+1)^3≤(p^r)^4)
    (cong : (b*(x+1))^2 ≡ a^2 [MOD p^r]) (big : 2^820≤x+1) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧
      10*(x+1).factorization q < (y+1).factorization q := by
  let E := tenExcess (x+1) (y+1)
  let D := p^(E.factorization p)
  apply SinglePrime.other same pr
  have cost : x+1 < 2^820*(E/D)^9 := match_concentration_far lt same div pr dx bp small high cong
  change E/D≠1
  intro eq
  rw [eq,one_pow,mul_one] at cost
  exact cost.not_ge big

/-- In particular the leading power and the offset may use the same prime. -/
theorem match_concentration_neighbors {x y p r : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (long : 21≤r) (big : 2^820≤x+1)
    (neighbor : x+1=p^r+p ∨ x+1+p=p^r) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧
      10*(x+1).factorization q < (y+1).factorization q := by
  have pp := pr.two_le
  have part : p^20+p≤p^r := by
    calc
      _ ≤ p^20+p^20 := Nat.add_le_add_left (Nat.le_self_pow (by decide : 20≠0) p) _
      _ = p^20*2 := by ring
      _ ≤ p^20*p := Nat.mul_le_mul_left _ pp
      _ ≤ p^r := by rw [←pow_succ];exact Nat.pow_le_pow_right pr.pos long
  have px := dvd_pow_self p (by omega : r≠0)
  have dx : p∣x+1 := by
    rcases neighbor with h|h
    · rw [h];exact dvd_add px (dvd_refl _)
    have d : p ∣ x+1+p := by rw [h];exact px
    exact (Nat.dvd_add_iff_left (dvd_refl p)).mpr d
  have high : (x+1)^3≤(p^r)^4 := by
    have xp : x+1≤2*p^r := by omega
    have hi : 8≤p^r := (Nat.pow_le_pow_left pp 3).trans
      (Nat.pow_le_pow_right pr.pos (by omega))
    calc
      _ ≤ (2*p^r)^3 := Nat.pow_le_pow_left xp _
      _ = 8*(p^r)^3 := by ring
      _ ≤ p^r*(p^r)^3 := Nat.mul_le_mul_right _ hi
      _ = _ := by ring
  apply match_concentration_away lt same div pr dx (by decide : 0<1)
    (a:=p) (by rw [max_eq_left pr.one_le];omega) high _ big
  rw [one_mul]
  rcases neighbor with h|h
  · apply Nat.ModEq.pow 2
    rw [h];simp [Nat.ModEq]
  apply Nat.ModEq.add_right_cancel' ((x+1)*p)
  rw [pow_two,pow_two,←mul_add,show p*p+(x+1)*p=(x+1+p)*p by ring,h]
  simp [Nat.ModEq]

theorem match_concentration_order {x y p q a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (qr : q.Prime) (oq : Odd q)
    (v : y+1=(x+1)*p^(q^a)) :
    5<p ∧ (p<q → 31≤p) ∧ (Odd (x+1) → p%8=1) ∧
    (∀ j : ℕ, p=2^j+1 → q=3 ∧ 3∣x+1 ∧ x%4=2) := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by by_contra! h;rw [show x=0 by omega,zero_dvd_iff] at l;omega
  have r := div 2 (by decide)
  exact ⟨lt_of_not_ge (fun low => no_small_prime_power_quotient hx lt same l r v pr low qr oq),
    large_exponent_prime hx lt same l r v pr qr,odd_quotient_residue hx lt same l r v pr oq.pow,
    fun _ h => fermat_order hx lt same l r v h qr oq⟩

#print axioms match_concentration_away
#print axioms match_concentration_neighbors
#print axioms match_concentration_order
end ErdosWoods.Three
