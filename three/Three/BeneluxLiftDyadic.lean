import Three.BeneluxLiftPell
import Three.BeneluxRecipCentre

/-!
# A large odd prime-power component of the center

Suppose (s−2)/2 is 4 or 16 times an odd prime power. The center prime
of large multiplicity must be the odd prime p. Its valuation shows that
the exponent k is even and that the square root of p^k divides the
smaller center. The remaining factor is small enough for Pell descent.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem dyadic_factor {x y s p k d : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (hp : p.Prime) (odd : p ≠ 2)
    (dd : d=2 ∨ d=4) (dec : s = 2*(1+d^2*p^k)) :
    ∃ i : ℕ, 0 < i ∧ k=2*i ∧ p^i ∣ x+1 := by
  obtain ⟨q,i,T,A,hq,hi,tx,_,fac,_,_,na,even⟩ := centre_residue hx lt same l m r eq
  have power : 2*d^2*p^k = q^(2*i)*A := by linarith only [fac,dec]
  have np : ¬2 ∣ p^k := fun h => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have q2 : q ≠ 2 := by
    rintro rfl
    have h := (even rfl).1
    have dvd : 64 ∣ 2*d^2*p^k := by
      rw [power];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 6 ≤ 2*i by omega)) _
    rcases dd with rfl|rfl <;> norm_num at dvd <;> omega
  have out : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have sub : ¬q ∣ 2*d^2 := by
    intro h
    have qd := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp h).resolve_left out)
    rcases dd with rfl|rfl
    · exact out qd
    exact out (hq.dvd_of_dvd_pow (show q ∣ 2^2 from qd))
  have dv : q ∣ 2*d^2*p^k := by
    rw [power]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  have qq := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dv).resolve_left sub)
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp qq
  subst q
  have nz : 0 < 2*d^2 := by
    have : 0 < d := by omega
    positivity
  have ta : A ≠ 0 := by
    rintro rfl
    rw [mul_zero] at power
    exact (Nat.mul_pos nz (Nat.pow_pos hp.pos)).ne' power
  have v := congrArg (fun z : ℕ => z.factorization p) power
  rw [Nat.factorization_mul nz.ne' (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ta,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd sub,Nat.factorization_eq_zero_of_not_dvd (na q2),
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,hp.factorization_self] at v
  exact ⟨i,hi,by omega,T,tx⟩

private theorem dyadic_odd_power {V p : ℕ} (vp : 0 < V) (odd : ¬2 ∣ V)
    (supp : ∀ q : ℕ, q.Prime → q ∣ V → q = 2 ∨ q = p) (d : ℕ)
    (ne : ¬ ∃ u : ℕ, d^2*V=u^2) :
    ∃ j : ℕ, V = p^(2*j+1) := by
  have unique (q : ℕ) (hq : q.Prime) (dq : q ∣ V) : q=p :=
    (supp q hq dq).resolve_left (fun e => odd (e ▸ dq))
  let n := V.primeFactorsList.length
  have f : V=p^n := Nat.eq_prime_pow_of_unique_prime_dvd vp.ne' (fun {q} => unique q)
  rcases Nat.even_or_odd n with ⟨j,h⟩|⟨j,h⟩
  · exact False.elim (ne ⟨d*p^j,by rw [f,h,pow_add,mul_pow,pow_two (p^j)]⟩)
  exact ⟨j,by rw [f,h]⟩

private theorem odd_square {n : ℕ} (h : ¬2 ∣ n) : n^2 ≡ 1 [MOD 8] := by
  rw [Nat.ModEq,Nat.pow_mod]
  have small : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases small with a|a|a|a <;> rw [a]

private theorem odd_exponent {p : ℕ} (h : ¬2 ∣ p) (j : ℕ) :
    p^(2*j+1) ≡ p [MOD 8] := by
  rw [pow_succ,pow_mul]
  simpa using ((odd_square h).pow j).mul_right p

private theorem drop_power {p d k j : ℕ} (hp : 1 < p)
    (hi : p^k < p^(2*j+1)) (even : ∃ i : ℕ, k=2*i)
    (dv : 1+d^2*p^k ∣ p^(2*j+1)+p^k) :
    ∃ n : ℕ, 1+d^2*p^k ∣ p^(2*n+1)+1 := by
  obtain ⟨i,rfl⟩ := even
  have h : i ≤ j := by
    by_contra! bad
    exact hi.not_ge (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨j-i,?_⟩
  have co : (1+d^2*p^(2*i)).Coprime (p^(2*i)) := by
    rw [Nat.coprime_iff_gcd_eq_one,mul_comm (d^2),Nat.gcd_add_mul_left_left]; simp
  apply co.dvd_of_dvd_mul_left
  rw [mul_add,←pow_add,mul_one,show 2*i+(2*(j-i)+1)=2*j+1 by omega]
  exact dv

private theorem even_split {X V p d k : ℕ}
    (dd : d=2 ∨ d=4) (hX : 0 < X) (e8 : 8 ∣ X)
    (red : p^k ≡ 1 [MOD 8])
    (eq : V+d^2*p^k = (1+d^2*p^k)*X^2) :
    ∃ U : ℕ, V=d^2*U ∧ p^k < U ∧ 1+d^2*p^k ∣ U+p^k ∧
      U%4=3 ∧ (d=2 → U%8=7) := by
  obtain ⟨T,tx⟩ : d ∣ X := by rcases dd with rfl|rfl <;> omega
  have dv : d^2 ∣ V := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right (d^2) (p^k))).mpr
    rw [eq,tx,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨U,rfl⟩ := dv
  have id : U+p^k = (1+d^2*p^k)*T^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d^2 from Nat.pow_pos (by omega))
    rw [tx] at eq
    nlinarith only [eq]
  have sq : 0 < T^2 := Nat.pow_pos (by by_contra! b; simp [Nat.eq_zero_of_le_zero b] at tx;omega)
  have high : p^k < U := by
    have g := Nat.le_mul_of_pos_right (1+d^2*p^k) sq
    have f := Nat.mul_le_mul_right (p^k) (show 2 ≤ d^2 by nlinarith [show 2 ≤ d by omega])
    omega
  refine ⟨U,rfl,high,⟨T^2,id⟩,?_⟩
  have pk : p^k%8=1 := red
  rcases dd with rfl|rfl
  · have t : 4 ∣ T := by omega
    have g := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd t 2) (1+2^2*p^k)
    norm_num at g id
    omega
  · have t : 2 ∣ T := by omega
    have g := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd t 2) (1+4^2*p^k)
    norm_num at g id
    omega

/-- When the multiplier has this shape, its odd exponent of growth
in the center quotient must pass one of two signed period tests. -/
theorem dyadic_period {x y s p k d : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (hp : p.Prime) (odd : p ≠ 2)
    (dd : d=2 ∨ d=4) (dec : s = 2*(1+d^2*p^k)) :
    (∃ i : ℕ, 0 < i ∧ k=2*i ∧ p^i ∣ x+1) ∧
      ((¬2 ∣ x+1 ∧ p%8=1 ∧ ∃ j : ℕ, p^(2*j+1) ≡ 1 [MOD 1+d^2*p^k]) ∨
       (8 ∣ x+1 ∧ p%4=3 ∧ (d=2 → p%8=7) ∧ ∃ j : ℕ, 1+d^2*p^k ∣ p^(2*j+1)+1)) := by
  obtain ⟨i,hi,ki,dx⟩ := dyadic_factor hx lt same l m r eq hp odd dd dec
  refine ⟨⟨i,hi,ki,dx⟩,?_⟩
  have no := Dividing.center_seven hx lt same l m r
  obtain ⟨V,hV⟩ := m
  have sub (q : ℕ) (hq : q.Prime) (dq : q ∣ V) : q ∣ x+1 :=
    Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hq.mem_primeFactors (show q ∣ y+1 by rw [hV]; exact dvd_mul_of_dvd_right dq _) (by omega)))
  have e : V+d^2*p^k = (1+d^2*p^k)*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    rw [dec] at eq
    linarith only [eq,hV,Nat.sub_add_cancel lt.le]
  have ns : ¬∃ u : ℕ, V=u^2 := by
    intro sq
    have pk : 3 ≤ p^i :=
      (show 3 ≤ p by have := hp.two_le; omega).trans (Nat.le_self_pow hi.ne' p)
    have cost : d^2+2 ≤ 2*(d*p^i) := by rcases dd with rfl|rfl <;> norm_num <;> omega
    have ev : V+(d*p^i)^2 = ((d*p^i)^2+1)*(x+1)^2 := by
      rw [mul_pow,←pow_mul,mul_comm i,←ki,add_comm _ 1]
      exact e
    have rigid := centre_rigid_factor (by omega) (by omega) (by omega) cost ev sub dx sq
    apply no
    rw [hV,rigid,←pow_succ']
    exact pow_dvd_pow _ (by decide)
  have choices (q : ℕ) (hq : q.Prime) (dq : q ∣ V) : q=2 ∨ q=p := by
    have div : q ∣ d^2*p^k := by
      apply (Nat.dvd_add_iff_right dq).mpr
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_pow (sub q hq dq) (by decide)) _
    rcases hq.dvd_mul.mp div with g|g
    · have h := hq.dvd_of_dvd_pow g
      have t : q ∣ 2 := by
        rcases dd with rfl|rfl
        · exact h
        exact hq.dvd_of_dvd_pow (show q ∣ 2^2 from h)
      exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp t)
    exact .inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow g))
  have op : ¬2 ∣ p := fun h => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  by_cases ox : 2 ∣ x+1
  · right
    have div : 4 ∣ V := by
      have dn := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (show 2 ∣ d by omega) 2) (p^k)
      exact (Nat.dvd_add_iff_left dn).mpr (by
        rw [e]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ox 2) _)
    have dv : 8 ∣ y+1 := by rw [hV]; exact Nat.mul_dvd_mul ox div
    have t := triple_mod_eight (by omega : 0 < x) (by omega : 0 < y) same
    have e8 : 8 ∣ x+1 := by omega
    have red : p^k ≡ 1 [MOD 8] := by rw [ki,pow_mul];simpa using (odd_square op).pow i
    obtain ⟨U,vu,high,dm,r4,r8⟩ := even_split dd (by omega) e8 red e
    obtain ⟨j,hj⟩ := dyadic_odd_power (by omega : 0 < U) (by omega)
      (fun q hq dq => choices q hq (by rw [vu];exact dvd_mul_of_dvd_right dq _))
      d (by rwa [←vu])
    rw [hj] at high dm r4 r8
    have t8 : p^(2*j+1)%8=p%8 := odd_exponent op j
    exact ⟨e8,by omega,by omega,drop_power hp.one_lt high ⟨i,ki⟩ dm⟩
  · left
    have ov : ¬2 ∣ V := fun h => ox (sub 2 Nat.prime_two h)
    obtain ⟨j,hj⟩ := dyadic_odd_power (by omega : 0 < V) ov choices 1 (by simpa using ns)
    have a : V ≡ 1 [MOD 8] := by
      apply Nat.ModEq.add_right_cancel' (d^2*p^k)
      rw [e]
      simpa using (odd_square ox).mul_left (1+d^2*p^k)
    have r8 := (odd_exponent op j).symm.trans (hj ▸ a : p^(2*j+1) ≡ 1 [MOD 8])
    refine ⟨ox,r8,j,?_⟩
    apply Nat.ModEq.add_right_cancel' (d^2*p^k)
    rw [←hj,e]
    simp [Nat.ModEq]

/-- Uniformly in the exponent, the prime must be ±1 modulo 8 for
(s−2)/2 = 4p^k. The residue 5 is also excluded for 16p^k. -/
theorem dyadic_exclusion {x y s p k d : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (hp : p.Prime)
    (dd : d=2 ∨ d=4) (bad : p%8=5 ∨ (d=2 ∧ p%8=3)) :
    s ≠ 2*(1+d^2*p^k) := by
  intro dec
  obtain ⟨_,h⟩ := dyadic_period hx lt same l m r eq hp (by omega) dd dec
  rcases h with ⟨_,_,_⟩|⟨_,_,c,_⟩
  · omega
  by_cases h : d=2
  · have := c h;omega
  omega

#print axioms dyadic_period
#print axioms dyadic_exclusion
end ErdosWoods.Three.Benelux.Shared
