import Three.BeneluxRecipPeriod

/-!
# Two endpoint bases after removing 3

At 587 and 803 the only center jump prime is 3. The orders of both
remaining endpoint bases share a factor of 293 or 9, respectively.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem remove_three {s x y d q h : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (sf : Squarefree d) (dec : s = 2 + d*3^2)
    (small : s<1000) (ph : 3<h)
    (pair : ∀ p : ℕ, p.Prime → p ∣ s+1 → p ≠ 3 → p=2 ∨ p=q)
    (a : ∀ n : ℕ, 2^n ≡ 1 [MOD s] → h ∣ n)
    (b : ∀ n : ℕ, q^n ≡ 1 [MOD s] → h ∣ n) : False := by
  have three : 3 ∣ x+1 := by
    rcases centre_split hx lt same l m r eq sf dec with hc|⟨p,hp,_,di,px,_⟩
    · exact False.elim ((by decide : ¬8 ∣ (3:ℕ)) hc.1)
    exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp di) ▸ px
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have bases (p : ℕ) (hp : p.Prime) (dv : p ∣ U*W) : p=2 ∨ p=q := by
    obtain ⟨ds,miss⟩ := supp p hp dv
    exact pair p hp ds (fun e => miss (e.symm ▸ three))
  have ne : x≠2 := by
    intro h2
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 from up.ne')
    obtain ⟨t,ht,td⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 from wp.ne')
    have dx : p ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right pd _) (by omega)))
    have dx' : t ∣ x+2 := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
      (ht.mem_primeFactors (show t ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right td _) (by omega)))
    rw [h2] at dx dx'
    have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dx
    have te := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp
      (ht.dvd_of_dvd_pow (show t ∣ 2^2 from dx'))
    rw [pe] at pd
    rw [te] at td
    have di := Nat.dvd_gcd pd td
    rw [cp.gcd_eq_one] at di
    exact Nat.prime_two.not_dvd_one di
  have size : s < 8*(x+1)^3 := lt_of_lt_of_le small
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : 5 ≤ x+1) 3))
  exact ph.not_ge (quotient_period hx lt same l r eq size bases a b)

theorem five_eighty_seven {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*587) : False := by
  have sf : Squarefree 65 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 5 13)).mpr
      ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 13).squarefree⟩
  refine remove_three (q:=7) (h:=293) hx lt same l m r eq sf (by decide)
    (by decide) (by decide) ?_ (period_certificate 2 (by decide) (by decide +kernel))
    (period_certificate 1 (by decide) (by decide +kernel))
  intro p hp dv ne
  have h := (hp.dvd_mul.mp (show p ∣ 3*(2^2*7^2) from dv)).resolve_left
    (fun t => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp t))
  rcases hp.dvd_mul.mp h with f|f
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow f))
  exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow f))

theorem eight_oh_three {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*803) : False := by
  refine remove_three (q:=67) (h:=9) hx lt same l m r eq (by decide : Nat.Prime 89).squarefree
    (by decide) (by decide) (by decide) ?_ (period_certificate 10 (by decide) (by decide +kernel))
    (period_certificate 4 (by decide) (by decide +kernel))
  intro p hp dv ne
  have h := (hp.dvd_mul.mp (show p ∣ 3*(2^2*67) from dv)).resolve_left
    (fun t => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp t))
  rcases hp.dvd_mul.mp h with f|f
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow f))
  exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp f)

#print axioms five_eighty_seven
#print axioms eight_oh_three
end ErdosWoods.Three.Benelux.Shared
