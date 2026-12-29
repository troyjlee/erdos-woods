import Three.BeneluxRecipSplit

/-!
# A removable square at the endpoints

When s is 17 modulo 27 the exponent of 3 in either endpoint quotient
is zero or two. After stripping this square, two possible prime bases
can be separated by coprimality. If neither can be the nonsquare part
of a unit congruent to 1, both endpoint quotients must be squares.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ErdosWoods.Three.Benelux.Shared

/-- This applies to either endpoint, with z=x or z=x−1. -/
theorem exponent_three {s U z : ℕ} (hs : s%27 = 17)
    (eq : 2*U = 2*(s+1)+z*(z+3)*s) : ¬3 ∣ U ∨ 9 ∣ U ∧ ¬27 ∣ U := by
  have mz : z ≡ z%27 [MOD 27] := (Nat.mod_mod _ _).symm
  have ms : s ≡ 17 [MOD 27] := hs
  have f := ((ms.add_right 1).mul_left 2).add ((mz.mul (mz.add_right 3)).mul ms)
  rw [←eq] at f
  have table : ∀ a : Fin 27, let b := (2*(17+1)+a.val*(a.val+3)*17)%27
                             ¬3 ∣ b ∨ b=9 ∨ b=18 := by decide +kernel
  have c := table ⟨z%27,Nat.mod_lt _ (by decide)⟩
  unfold Nat.ModEq at f
  dsimp only at c
  rw [←f] at c
  omega

private theorem strip {U : ℕ} (big : 9 < U) (h : ¬3 ∣ U ∨ 9 ∣ U ∧ ¬27 ∣ U) :
    ∃ v w : ℕ, 1 < v ∧ ¬3 ∣ v ∧ U = v*w^2 := by
  rcases h with n | ⟨⟨u,hu⟩,miss⟩
  · exact ⟨U,1,by omega,n,by simp⟩
  exact ⟨u,3,by omega,by omega,by omega⟩

private theorem single {A u v a b M : ℕ} (hu : 1 < u) (hv : 1 < v)
    (supp : ∀ p : ℕ, p.Prime → p ∣ u*v → p=a ∨ p=b)
    (cp : u.Coprime v) (h : A ≡ 1 [MOD M]) (sq : ∃ t : ℕ, A = u*t^2)
    (na : ∀ z : Fin M, ¬ a*z.val^2 ≡ 1 [MOD M])
    (nb : ∀ z : Fin M, ¬ b*z.val^2 ≡ 1 [MOD M]) (pos : 0 < M) :
    ∃ z : ℕ, A=z^2 := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have left := supp p hp (dvd_mul_of_dvd_left dp _)
  have right := supp q hq (dvd_mul_of_dvd_right dq _)
  have dis (t : ℕ) (pr : t.Prime) (d : t ∣ u) : t ≠ q := by
    intro e
    have g := Nat.dvd_gcd d (show t ∣ v by rwa [e])
    rw [cp.gcd_eq_one] at g
    exact pr.not_dvd_one g
  have ne := dis p hp dp
  have prime : u = p^u.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro t ht dt
    have alt := supp t ht (dvd_mul_of_dvd_left dt _)
    have miss := dis t ht dt
    omega
  obtain ⟨t,ht⟩ := sq
  rw [prime] at ht
  rcases Nat.even_or_odd u.primeFactorsList.length with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨p^k*t,by rw [ht,hk,pow_add]; ring⟩
  have f : A = p*(p^k*t)^2 := by rw [ht,hk,pow_succ,pow_mul];ring
  rw [f] at h
  have z : (p^k*t)%M ≡ p^k*t [MOD M] := Nat.mod_mod _ _
  have r := ((z.pow 2).mul_left p).trans h
  have no : ∀ i : Fin M, ¬p*i.val^2 ≡ 1 [MOD M] := by
    rcases left with rfl|rfl
    · exact na
    exact nb
  exact (no ⟨(p^k*t)%M,Nat.mod_lt _ pos⟩ r).elim

/-- If s is 17 modulo 27, there must be a third prime base other
than 3 or one of the two bases must pass the square test. -/
theorem nine_obstruction {x y s M a b : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (hs : s%27 = 17)
    (mod : M ∣ s*(x+1)) (odd : M.Coprime 2)
    (bases : ∀ p : ℕ, p.Prime → p ∣ s+1 → ¬p ∣ x+1 → p ≠ 3 → p=a ∨ p=b)
    (na : ∀ z : Fin M, ¬ a*z.val^2 ≡ 1 [MOD M])
    (nb : ∀ z : Fin M, ¬ b*z.val^2 ≡ 1 [MOD M]) : False := by
  have no := endpoint_no_squares hx lt same
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨_,_,cp,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2+s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2+s*(x+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have f' : 2*U = 2*(s+1)+x*(x+3)*s := by linarith only [f]
  have g' : 2*W = 2*(s+1)+(x-1)*(x-1+3)*s := by
    rw [show x-1+3=x+2 by omega]
    have h := congrArg (fun z => z*(x+2)*s) (Nat.sub_add_cancel (by omega : 1 ≤ x))
    linarith only [g,h]
  have pos : 0 < M := Nat.pos_of_dvd_of_pos mod (Nat.mul_pos (by omega) (by omega))
  have unit (c d : ℕ) (h : 2*c=2+s*(x+1)*d) : c ≡ 1 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime odd.gcd_eq_one
    rw [h,mul_one]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left mod d)).add_left 2)
  obtain ⟨u,i,hu,nu,ui⟩ := strip (by omega : 9 < U) (exponent_three hs f')
  obtain ⟨w,j,hw,nw,wj⟩ := strip (by omega : 9 < W) (exponent_three hs g')
  have du : u ∣ U := ⟨_,ui⟩
  have dw : w ∣ W := ⟨_,wj⟩
  have cop := (cp.of_dvd_left du).of_dvd_right dw
  have sub (p : ℕ) (hp : p.Prime) (dv : p ∣ u*w) : p=a ∨ p=b := by
    obtain ⟨d,t⟩ := supp p hp (dv.trans (mul_dvd_mul du dw))
    exact bases p hp d t (fun bad => ((Nat.prime_three.dvd_mul).not.mpr
      (not_or.mpr ⟨nu,nw⟩)) (bad ▸ dv))
  obtain ⟨c,hc⟩ := single hu hw sub cop (unit _ _ f) ⟨i,ui⟩ na nb pos
  obtain ⟨d,hd⟩ := single hw hu (by rw [mul_comm w u];exact sub) cop.symm
    (unit _ _ g) ⟨j,wj⟩ na nb pos
  exact no ⟨c,d,by rw [l,hc],by rw [r,hd]⟩

/-- The square part of 825 forces 5 into the center, and neither of
the remaining bases 2,23 passes the square test at 5. -/
theorem eight_twenty_seven {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*827) : False := by
  have five : 5 ∣ x+1 := by
    rcases centre_split (d:=33) (n:=5) hx lt same l m r eq
        (by decide +kernel) (by decide) with h | ⟨p,hp,_,dv,dx,_⟩
    · exact False.elim ((by decide : ¬8 ∣ (5:ℕ)) h.1)
    exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp dv) ▸ dx
  apply nine_obstruction (a:=2) (b:=23) hx lt same l r eq (by decide)
    (dvd_mul_of_dvd_right five _) (by decide) _ (by decide) (by decide)
  intro p hp dvd _ ne
  rcases hp.dvd_mul.mp (show p ∣ 3^2*(2^2*23) from dvd) with t|t
  · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow t)))
  rcases hp.dvd_mul.mp t with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  exact .inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)

#print axioms exponent_three
#print axioms nine_obstruction
#print axioms eight_twenty_seven
end ErdosWoods.Three.Benelux.Shared
