import Three.BeneluxTightCharge
import Three.BeneluxTightFourth

/-!
# The forward pattern 2, 4, 5

The reciprocal exponents sum to 19/20. The square–fourth comparison
forces decreases at all three positions. Retaining distinct decreasing
primes saves the full cost of the reverse square test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Tight

private theorem drop_four {x y i g f : ℕ} (high : 2^29 ≤ y) (lower : y^2 ≤ 2^7*x^3)
    (small : (x+i).gcd (y+i) * g * f < 2*y) (rest : y^9 ≤ g^20 * f^20) :
    ¬ x+i ∣ y+i := by
  intro div
  rw [Nat.gcd_eq_left div] at small
  have upper : x^20 < 2^20*y^11 := by
    apply (Nat.mul_lt_mul_right (by positivity : 0 < y^9)).mp
    calc
      x^20*y^9 ≤ (x+i)^20*(g^20*f^20) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) rest
      _ = ((x+i)*g*f)^20 := by rw [mul_pow,mul_pow, mul_assoc]
      _ < (2*y)^20 := Nat.pow_lt_pow_left small (by decide)
      _ = 2^20*y^11*y^9 := by rw [mul_pow,mul_assoc, ←pow_add]
  exact conflict high lower upper (by decide) (by decide) (by decide)

/-- The square, fourth and fifth positions each have a decreasing prime.
Keeping the costs of the two larger decreases together saves a factor
of 2^19 even after paying for endpoint overlap. -/
theorem losses_four {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5) :
    2^42 < y ∧ y^2 ≤ 2^7*x^3 ∧
      (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k) ∧
      2^19 * ((x+i).gcd (y+i))^20 < y^11 := by
  have high := size hx lt same
  have lower := square_fourth hx lt high hi hj ij sq quart
  have small := product hx lt hi hj hk ij jk ik
  have a := pow_dvd_pow_of_dvd sq 10
  have b := pow_dvd_pow_of_dvd quart 5
  have c := pow_dvd_pow_of_dvd fifth 4
  rw [←pow_mul] at a b c
  have h1 := (Nat.pow_le_pow_left (by omega : y ≤ y+i) 10).trans
    (weighted_gcd (by omega) (by decide) a)
  have h2 := (Nat.pow_le_pow_left (by omega : y ≤ y+j) 5).trans
    (weighted_gcd (by omega) (by decide) b)
  have h3 := (Nat.pow_le_pow_left (by omega : y ≤ y+k) 4).trans
    (weighted_gcd (by omega) (by decide) c)
  have d₁ := drop_four high lower small (by simpa only [←pow_add] using Nat.mul_le_mul h2 h3)
  have d₂ := drop_four high lower (product hx lt hj hi hk ij.symm ik jk) (by
    have h := Nat.mul_le_mul h1 h3
    rw [←pow_add] at h
    exact (Nat.pow_le_pow_right (hx.trans lt) (by decide)).trans h)
  have d₃ := drop_four high lower (product hx lt hk hi hj ik.symm ij jk.symm) (by
    have h := Nat.mul_le_mul h1 h2
    rw [←pow_add] at h
    exact (Nat.pow_le_pow_right (hx.trans lt) (by decide)).trans h)
  obtain ⟨p,P,pd,pa⟩ := witness hx (same i hi) d₁ (by decide) a
  obtain ⟨q,Q,qd,qb⟩ := witness hx (same j hj) d₂ (by decide) b
  obtain ⟨r,R,rd,rc⟩ := witness hx (same k hk) d₃ (by decide) c
  obtain ⟨t,u,v⟩ := costs P Q R (distinct hi hj ij P pd qd)
    (distinct hj hk jk Q qd rd) (distinct hi hk ik P pd rd)
  refine ⟨?_,lower,d₁,d₂,d₃,charge (hx.trans lt) (by decide) (by decide) ?_ small qb rc⟩
  · have bill : 2^20*2^42 ≤ p^10*q^15*r^16 := by
      calc
        _ ≤ 30^10*6^5*2 := by decide
        _ ≤ (p*q*r)^10*(q*r)^5*r := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left u _)) v
        _ = _ := by ring
    apply (Nat.mul_lt_mul_left (by decide : 0 < 2^20)).mp
    apply (Nat.mul_lt_mul_right (by positivity : 0 < y^19)).mp
    calc
      _ ≤ (p^10*q^15*r^16)*y^19 := Nat.mul_le_mul_right _ bill
      _ = p^10*y^10*(q^15*y^5)*(r^16*y^4) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul pa qb) rc
      _ < (2*y)^20 := by
        rw [←mul_pow, ←mul_pow]
        exact Nat.pow_lt_pow_left small (by decide)
      _ = 2^20*y*y^19 := by rw [mul_pow,mul_assoc,←pow_succ']
  · calc
      _ ≤ 6^15*2 := by decide
      _ ≤ (q*r)^15*r := Nat.mul_le_mul (Nat.pow_le_pow_left u _) v
      _ = q^15*r^16 := by ring

/-- At the respective positions no reverse square, sixth or seventh
power suffices. -/
theorem individual_four {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5) :
    (¬ x+i ∣ (y+i)^2) ∧ (¬ x+j ∣ (y+j)^6) ∧ (¬ x+k ∣ (y+k)^7) := by
  obtain ⟨high,low,d₁,d₂,d₃,lim⟩ := losses_four hx lt same hi hj hk ij jk ik sq quart fifth
  have a := pow_dvd_pow_of_dvd sq 10
  have b := pow_dvd_pow_of_dvd quart 5
  have c := pow_dvd_pow_of_dvd fifth 4
  rw [←pow_mul] at a b c
  have h1 := loss_two hx lt (same i hi) d₁ (by decide) a
  have h2 := loss_two hx lt (same j hj) d₂ (by decide) b
  have h3 := loss_two hx lt (same k hk) d₃ (by decide) c
  refine ⟨?_,?_,?_⟩
  · exact prohibit (c:=13) hx (by decide) (by decide) (by decide) sq lim high.le low
      (by decide) (by decide) (by decide) (by decide)
  · have lim' := charge (hx.trans lt) (by decide : 0 < 20) (w:=6) (d:=6) (by decide) (by decide)
      (product hx lt hj hi hk ij.symm ik jk) h1 h3
    exact prohibit (c:=38) hx (by decide) (by decide) (by decide) quart lim' high.le low
      (by decide) (by decide) (by decide) (by decide)
  · have lim' := charge (hx.trans lt) (by decide : 0 < 20) (w:=5) (d:=5) (by decide) (by decide)
      (product hx lt hk hi hj ik.symm ij jk.symm) h1 h2
    exact prohibit (c:=50) hx (by decide) (by decide) (by decide) fifth lim' high.le low
      (by decide) (by decide) (by decide) (by decide)

#print axioms losses_four
#print axioms individual_four
end ErdosWoods.Three.Benelux.Tight
