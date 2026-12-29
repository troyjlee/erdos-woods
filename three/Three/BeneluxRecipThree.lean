import Three.BeneluxRecipPeriod

/-!
# Removing 3 from the support of the endpoint quotients

When 9 does not divide s+1, a factor 3 in either quotient occurs only
once. A modulus where every other available prime is a t-th root of
unity but 3 is not can therefore exclude 3 altogether.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared

private theorem roots {M t z : ℕ} (hz : 0 < z)
    (h : ∀ p : ℕ, p.Prime → p ∣ z → p^t ≡ 1 [MOD M]) : z^t ≡ 1 [MOD M] := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases one : z = 1
    · rw [one,one_pow]
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd one
    have d := Nat.div_dvd_of_dvd hp'
    have a := Nat.div_lt_self hz hp.one_lt
    have b := Nat.div_pos (Nat.le_of_dvd hz hp') hp.pos
    have r := (h p hp hp').mul (ih (z/p) a b (fun q hq dq => h q hq (dq.trans d)))
    rw [←mul_pow,Nat.mul_div_cancel' hp',one_mul] at r
    exact r

private theorem discard {z s X V U M t : ℕ} (vp : 1 < V)
    (sub : ∀ p : ℕ, p.Prime → p ∣ V → p ∣ z)
    (supp : ∀ p : ℕ, p.Prime → p ∣ V → p ∣ s+1 ∧ ¬p ∣ X)
    (e : 2*V = 2*(s+1)+z*U*s) (rel : 3 ∣ z → 3 ∣ U)
    (unit : V ≡ 1 [MOD M]) (n9 : ¬9 ∣ s+1)
    (miss : ¬3^t ≡ 1 [MOD M])
    (all : ∀ p : ℕ, p.Prime → p ∣ s+1 → ¬p ∣ X → p ≠ 3 → p^t ≡ 1 [MOD M]) :
    ¬3 ∣ V := by
  intro h
  have dz := sub 3 Nat.prime_three h
  have n : ¬9 ∣ V := by
    intro hi
    have f : 9 ∣ z*U*s := dvd_mul_of_dvd_left (Nat.mul_dvd_mul dz (rel dz)) s
    have g := dvd_mul_of_dvd_right hi 2
    rw [e,←Nat.dvd_add_iff_left f] at g
    exact n9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left g)
  obtain ⟨w,hw⟩ := h
  have pos : 0 < w := by omega
  have ord : w^t ≡ 1 [MOD M] := by
    apply roots pos
    intro p hp dp
    obtain ⟨a,b⟩ := supp p hp (by rw [hw];exact dvd_mul_of_dvd_right dp _)
    exact all p hp a b (fun bad => n (by rw [hw]; exact Nat.mul_dvd_mul_left 3 (bad ▸ dp)))
  have r := unit.pow t
  rw [hw,mul_pow,one_pow] at r
  apply miss
  have a := (ord.mul_left (3^t)).symm.trans r
  rwa [mul_one] at a

/-- Remove 3 when an odd modulus dividing s(x+1) separates it
from all other endpoint bases. One can also omit the center primes
from the root-of-unity test. -/
theorem omit_three {x y s U W M t : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (n9 : ¬9 ∣ s+1) (mod : M ∣ s*(x+1)) (odd : M.Coprime 2)
    (miss : ¬3^t ≡ 1 [MOD M])
    (all : ∀ p : ℕ, p.Prime → p ∣ s+1 → ¬p ∣ x+1 → p ≠ 3 → p^t ≡ 1 [MOD M]) :
    ¬3 ∣ U*W := by
  obtain ⟨up,wp,_,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2+s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2+s*(x+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have one (a b : ℕ) (h : 2*a=2+s*(x+1)*b) : a ≡ 1 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime odd.gcd_eq_one
    rw [h,mul_one]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left mod b)).add_left 2)
  intro div
  rcases Nat.prime_three.dvd_mul.mp div with du|dw
  · have sub (p : ℕ) (hp : p.Prime) (dv : p ∣ U) : p ∣ x :=
      Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
        (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right dv _) (by omega)))
    exact discard (U:=x+3) up sub (fun p hp d => supp p hp (dvd_mul_of_dvd_left d _))
      (by linarith only [f]) (by omega) (one _ _ f) n9 miss all du
  have sub (p : ℕ) (hp : p.Prime) (dv : p ∣ W) : p ∣ x+2 :=
    Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right dv _) (by omega)))
  have e' := congrArg (fun a => (x+2)*a*s) (Nat.sub_add_cancel (by omega : 1 ≤ x))
  exact discard (U:=x-1) wp sub (fun p hp d => supp p hp (dvd_mul_of_dvd_right d _))
    (by linarith only [g,e']) (by omega) (one _ _ g) n9 miss all dw

/-- The center prime is 7. Modulo 7 the possible endpoint bases 2 and 37
have cube 1, but 3 does not. Removing 3 leaves bases whose periods
modulo 443 share the factor 13. -/
theorem four_forty_three {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*443) : False := by
  have seven : 7 ∣ x+1 := by
    obtain ⟨p,hp,dv,px,good⟩ := centre_square (n:=21) hx lt same l m r eq (by decide)
    rcases hp.dvd_mul.mp (show p ∣ 3*7 from dv) with d|d
    · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d
      omega
    exact ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d) ▸ px
  have size : 443 < 8*(x+1)^3 := lt_of_lt_of_le (by decide : 443 < 8*7^3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) seven) _))
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨_,_,_,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have pair (p : ℕ) (hp : p.Prime) (dv : p ∣ 443+1) (ne : p ≠ 3) : p=2 ∨ p=37 := by
    have d := (hp.dvd_mul.mp (show p ∣ 3*(2^2*37) from dv)).resolve_left
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    rcases hp.dvd_mul.mp d with a|b
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow a))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp b)
  have no := omit_three (t:=3) hx lt same l r eq (by decide) (dvd_mul_of_dvd_right seven _)
    (by decide) (by decide) (by
      intro p hp dv _ ne
      rcases pair p hp dv ne with rfl|rfl <;> decide)
  have bases (p : ℕ) (hp : p.Prime) (dv : p ∣ U*W) : p=2 ∨ p=37 :=
    pair p hp (supp p hp dv).1 (fun bad => no (bad ▸ dv))
  have h := quotient_period (d:=13) hx lt same l r eq size bases
    (period_certificate 34 (by decide) (by decide +kernel))
    (period_certificate 17 (by decide) (by decide +kernel))
  omega

#print axioms omit_three
#print axioms four_forty_three
end ErdosWoods.Three.Benelux.Shared
