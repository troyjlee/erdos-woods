import Match.ConcentratedSupportRoots

/-!
# The neutral centre when an endpoint quotient is square

If XP⁹ divides Y and X=P Q, a square quotient at either end forces
both neighbours of its root to have a large common divisor with Q.
In particular, Q cannot be a prime power at a large centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three
namespace ConcentratedSupport

theorem endpoint_unit {x y T : ℕ} (lt : x<y) (dv : x+1∣y+1)
    (form : y=x*T ∨ y+2=(x+2)*T) : 1≤T ∧ x+1∣T-1 := by
  have tp : 1≤T := by
    by_contra! bad
    rw [show T=0 by omega,mul_zero,mul_zero] at form
    omega
  have g : x+1∣y-x := by simpa using Nat.dvd_sub dv (dvd_refl (x+1))
  refine ⟨tp,?_⟩
  rcases form with a|a
  · apply (show (x+1).Coprime x by simp).dvd_of_dvd_mul_left
    rwa [Nat.mul_sub,mul_one,←a]
  apply (show (x+1).Coprime (x+2) by
    change (x+1).Coprime (x+1+1)
    simp).dvd_of_dvd_mul_left
  rwa [Nat.mul_sub,mul_one,←a,Nat.add_sub_add_right]

end ConcentratedSupport
open ConcentratedSupport

variable {x y P Q z : ℕ}

theorem square_endpoint_split (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (split : x+1=P*Q) (paid : (x+1)*P^9∣y+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) :
    x+1<2^229*(Q.gcd (z-1))^10 ∧ x+1<2^229*(Q.gcd (z+1))^10 := by
  obtain ⟨tp,hit⟩ := endpoint_unit lt (div 1 (by decide)) form
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at tp;norm_num at tp
  have eq : (z-1)*(z+1)=z^2-1 := by
    have h := congrArg (fun t => t*(z+1)) (Nat.sub_add_cancel zp)
    have e : (z-1)*(z+1)+1=z^2 := by linarith only [h]
    omega
  have d : Q∣(z-1)*(z+1) := by
    rw [eq]
    exact dvd_trans (split ▸ dvd_mul_left Q P : Q∣x+1) hit
  obtain ⟨A,B,am,bp,ab⟩ := Nat.dvd_mul.mp d
  have h₁ := root_complement lt same div (show x+1=P*(B*A) by rw [mul_comm B,ab,split])
    paid (by decide : 2≤2) form (.inr ⟨rfl,bp⟩)
  have h₂ := root_complement lt same div (show x+1=P*(A*B) by rw [ab,split])
    paid (by decide : 2≤2) form (.inl am)
  have qp := Nat.pos_of_mul_pos_left (by omega : 0<P*Q)
  have a := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (z-1) qp)
    (Nat.dvd_gcd (ab ▸ dvd_mul_right A B : A∣Q) am)
  have b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (z+1) qp)
    (Nat.dvd_gcd (ab ▸ dvd_mul_left B A : B∣Q) bp)
  exact ⟨h₁.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)),
    h₂.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))⟩

/-- With a square endpoint quotient, no single prime power accounts for
the remaining centre even up to a cofactor smaller than X^(1/10) / 2^24. -/
theorem square_endpoint_cofactor {m q a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (split : x+1=P*(m*q^a)) (paid : (x+1)*P^9∣y+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) (pr : q.Prime) :
    x+1<2^239*m^10 := by
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at form;norm_num at form;omega
  have mp := Nat.pos_of_mul_pos_left (by omega : 0<P*(m*q^a))
  have gcd_factor (u : ℕ) : ∃ b : ℕ, q^b∣u ∧ (m*q^a).gcd u ≤ m*q^b := by
    obtain ⟨b,_,e⟩ := (Nat.dvd_prime_pow pr).mp (Nat.gcd_dvd_left (q^a) u)
    refine ⟨b,e ▸ Nat.gcd_dvd_right (q^a) u,?_⟩
    rw [←e,←Nat.gcd_mul_left]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ u) ((Nat.gcd_dvd_right _ u).trans (dvd_mul_left _ _)))
  obtain ⟨b,db,eb⟩ := gcd_factor (z-1)
  obtain ⟨c,dc,ec⟩ := gcd_factor (z+1)
  have two : q^(min b c)∣2 := by
    have e := (pow_dvd_pow q (min_le_left b c)).trans db
    have f := (pow_dvd_pow q (min_le_right b c)).trans dc
    exact (show z+1-(z-1)=2 by omega) ▸ Nat.dvd_sub f e
  have hi := Nat.le_of_dvd (by decide : 0<2) two
  have cost {g : ℕ} (small : g≤m*q^(min b c)) : 2^229*g^10≤2^239*m^10 := by
    calc
      _ ≤ 2^229*(m*2)^10 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (small.trans (Nat.mul_le_mul_left _ hi)) _)
      _ = _ := by ring
  obtain ⟨left,right⟩ := square_endpoint_split lt same div split paid form
  rcases le_total b c with e|e
  · exact left.trans_le (cost (by rwa [min_eq_left e]))
  exact right.trans_le (cost (by rwa [min_eq_right e]))

#print axioms square_endpoint_split
#print axioms square_endpoint_cofactor
end ErdosWoods.Three
