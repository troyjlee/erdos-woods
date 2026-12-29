import Three.BeneluxRecipPell
import Three.BeneluxCenterSeven

/-!
# The multiplier cannot be twice a successor of a prime power

The center identity reads V+N=(N+1)X² with N=(s−2)/2. If N is a
power of p, the center support forces V to be a power of p as well.
The congruence V=1 modulo N+1 makes V a square, and comparison of
p-adic orders makes N a square dividing X². The supported negative
Pell theorem then gives Y=X⁵, impossible in a matching triple.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

/-- A square quotient at a multiplier 2+2m² cannot have m dividing X. -/
theorem centre_rigid {X V m : ℕ} (hm : 0 < m) (hX : 0 < X)
    (eq : V+m^2 = (m^2+1)*X^2)
    (supp : ∀ p : ℕ, p.Prime → p ∣ V → p ∣ X)
    (div : m ∣ X) (square : ∃ u : ℕ, V=u^2) : V = X^4 := by
  obtain ⟨u,rfl⟩ := square
  obtain ⟨T,rfl⟩ := div
  have dv : m^2 ∣ u^2 := by
    apply (Nat.dvd_add_iff_left (dvd_refl (m^2))).mpr
    rw [eq,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨a,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
  have pell : a^2 + 1 = (m^2+1)*T^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hm : 0 < m^2)
    rw [mul_pow,mul_pow] at eq
    nlinarith only [eq]
  have pa : 0 < a := by
    have t := Nat.pos_of_mul_pos_left hX
    by_contra! h
    have h' : 1 ≤ T^2 := Nat.pow_pos t
    have u := Nat.mul_le_mul_left (m^2+1) h'
    rw [show a=0 by omega] at pell
    nlinarith
  have sub (p : ℕ) (hp : p.Prime) (ha : p ∣ a) : p ∣ m := by
    have dx := supp p hp (dvd_pow (dvd_mul_of_dvd_right ha m) (by decide))
    rcases hp.dvd_mul.mp dx with h|h
    · exact h
    exact False.elim (hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow ha (by decide : 2 ≠ 0))).mpr
      (by rw [pell]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)))
  obtain ⟨rfl,rfl⟩ := NegativePell.supported hm pa pell sub
  ring

theorem quotient_square_index {p j k : ℕ} (big : 1 < p^j)
    (res : p^k ≡ 1 [MOD p^j+1]) : ∃ u : ℕ, p^k = u^2 := by
  rcases Nat.even_or_odd k with ⟨w,hw⟩|⟨w,hw⟩
  · exact ⟨p^w,by rw [hw,pow_add,pow_two]⟩
  have neg : (p^j)^2 ≡ 1 [MOD p^j+1] := by
    apply Nat.ModEq.add_right_cancel' (p^j)
    rw [show (p^j)^2+p^j = p^j*(p^j+1) by ring, add_comm 1]
    simp [Nat.ModEq]
  have f := res.pow j
  rw [one_pow,Nat.pow_right_comm,hw,pow_succ,pow_mul] at f
  have g := (neg.pow w).mul_right (p^j)
  rw [one_pow,one_mul] at g
  have e := g.symm.trans f
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : p^j < p^j+1),
    Nat.mod_eq_of_lt (by omega : 1 < p^j+1)] at e
  omega

private theorem order {X p j k : ℕ} (hp : p.Prime) (hj : 0 < j) (jk : j < k)
    (eq : p^k+p^j = (p^j+1)*X^2) (hx : 0 < X) : j = 2*X.factorization p := by
  have g (n : ℕ) (h : 0 < n) : (p^n+1).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun bad => hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p h.ne')).mpr bad)
  have rewrite_k : p^k+p^j = p^j*(p^(k-j)+1) := by
    rw [mul_add,←pow_add,Nat.add_sub_of_le jk.le,mul_one]
  have h := congrArg (fun z : ℕ => z.factorization p) (rewrite_k.symm.trans eq)
  rw [Nat.factorization_mul (Nat.pow_pos hp.pos).ne' (by omega),Finsupp.add_apply,
      Nat.factorization_mul (by omega) (pow_ne_zero 2 hx.ne'),Finsupp.add_apply,
      g j hj,g (k-j) (by omega),Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      hp.factorization_self,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  omega

/-- A center equation with N a nontrivial prime power forces the
dependent solution. This only needs the support inclusion for V. -/
theorem centre_power {X V p j : ℕ} (hx : 1 < X) (hp : p.Prime) (hj : 0 < j)
    (eq : V+p^j = (p^j+1)*X^2)
    (supp : ∀ q : ℕ, q.Prime → q ∣ V → q ∣ X) : V = X^4 := by
  have big := one_lt_pow₀ hp.one_lt hj.ne'
  have bound : p^j < V := by
    have h := Nat.mul_le_mul_left (p^j+1) (Nat.pow_le_pow_left hx 2)
    nlinarith only [h,eq]
  have prime (q : ℕ) (hq : q.Prime) (dq : q ∣ V) : q = p := by
    apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
    apply hq.dvd_of_dvd_pow (n:=j)
    apply (Nat.dvd_add_iff_right dq).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow (supp q hq dq) (by decide)) _
  let k := V.primeFactorsList.length
  have vk : V = p^k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {q} => prime q)
  have jk : j < k := by
    by_contra! h
    exact bound.not_ge (vk.le.trans (Nat.pow_le_pow_right hp.pos h))
  have res : p^k ≡ 1 [MOD p^j+1] := by
    apply Nat.ModEq.add_right_cancel' (p^j)
    rw [←vk,eq,add_comm 1]
    simp [Nat.ModEq]
  have square : ∃ u : ℕ, V=u^2 := by rw [vk];exact quotient_square_index big res
  have ord := order hp hj jk (by rw [←vk];exact eq) (by omega : 0 < X)
  rw [ord,mul_comm 2,pow_mul] at eq
  exact centre_rigid (Nat.pow_pos hp.pos) (by omega) eq supp (Nat.ordProj_dvd _ _) square

/-- A matching triple with all three divisibilities cannot have
s=2(1+p^j) for any prime p or exponent j. -/
theorem centre_not_power {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    {p : ℕ} (hp : p.Prime) (j : ℕ) : s ≠ 2*(1+p^j) := by
  intro bad
  obtain ⟨t,ht,et⟩ := dividing_gap hx lt same l m r
  have se : s = t := Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans et)
  have hj : 0 < j := by by_contra! h; rw [show j=0 by omega,pow_zero] at bad; omega
  have no := Dividing.center_seven hx lt same l m r
  obtain ⟨V,hV⟩ := m
  have sub (q : ℕ) (hq : q.Prime) (dq : q ∣ V) : q ∣ x+1 :=
    Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hq.mem_primeFactors (show q ∣ y+1 by rw [hV]; exact dvd_mul_of_dvd_right dq _) (by omega)))
  have e : V+p^j = (p^j+1)*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    rw [bad] at eq
    linarith only [eq,hV,Nat.sub_add_cancel lt.le]
  have rigid := centre_power (by omega) hp hj e sub
  apply no
  rw [hV,rigid,←pow_succ']
  exact pow_dvd_pow _ (by decide)

#print axioms centre_rigid
#print axioms centre_power
#print axioms centre_not_power
end ErdosWoods.Three.Benelux.Shared
