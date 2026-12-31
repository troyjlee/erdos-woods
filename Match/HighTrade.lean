import Match.HighAverage

/-! # A small selected part forces a larger ratio at one of its primes -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2200
namespace ErdosWoods.Three
open Benelux Benelux.Shared
variable {x y : ℕ}

private theorem fourth {X E : ℕ} (large : 2^94≤X)
    (cases : X<2^47*E^2 ∨ X^5<2^70*E^16) : X<E^4 := by
  by_contra! le
  rcases cases with a|b
  · have h := Nat.pow_lt_pow_left a (by decide : 2≠0)
    exact h.not_ge (calc
      _ = 2^94*E^4 := by ring
      _ ≤ X*X := Nat.mul_le_mul large le
      _ = _ := by ring)
  · have low : 2^70≤X := (by decide +kernel : (2:ℕ)^70≤2^94).trans large
    exact b.not_ge (calc
      _ = 2^70*(E^4)^4 := by ring
      _ ≤ X*X^4 := Nat.mul_le_mul low (Nat.pow_le_pow_left le _)
      _ = _ := by ring)

theorem match_high_trade {t : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let P := highPart X Y
    ((2^94≤X ∧ P^(4*t)≤X) ∨ (2^720≤X ∧ P^(2*t)≤X)) →
    ∃ p : ℕ, p.Prime ∧ p∣P ∧ (10+t)*X.factorization p < Y.factorization p := by
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  let P := highPart (x+1) (y+1)
  let E := tenExcess (x+1) (y+1)
  have pp : 0<P := highPart_pos _ _
  suffices ¬y+1∣(x+1)^(10+t) →
      ∃ p : ℕ, p.Prime ∧ p∣P ∧ (10+t)*(x+1).factorization p < (y+1).factorization p by
    dsimp only
    intro condition
    apply this
    intro dv
    have cap : (y+1)^1∣(x+1)^(10*1+t) := by simpa using dv
    rcases condition with ⟨hx,b⟩|⟨hx,b⟩
    · have le : E≤P^t := Nat.le_of_dvd (by positivity) (by
        simpa only [pow_one] using tenExcess_le xp yp cap)
      have cases := (match_high_mass lt same div).2
      have f : x+1<E^4 := fourth hx (cases.imp_right And.left)
      exact f.not_ge (calc
        _ ≤ (P^t)^4 := Nat.pow_le_pow_left le _
        _ = P^(4*t) := by rw [←pow_mul,mul_comm t]
        _ ≤ _ := b)
    · have a := (match_high_rational lt same div (by decide : 0<1) cap).2 hx
      rw [pow_one] at a
      exact a.not_ge b
  intro no
  obtain ⟨p,pr,d,u⟩ := high_factor xp yp (same 1 (by decide)) no
  rw [add_mul] at u
  refine ⟨p,pr,(highPart_prime_iff xp pr).mpr ⟨d,by omega⟩,?_⟩
  rwa [add_mul]

#print axioms match_high_trade
end ErdosWoods.Three
