import Three.BeneluxScoreClasses

/-!
# Congruences between the three quotient classes

The square factor of each quotient has all its primes in the same
support as the quotient. One can therefore test powers of its squarefree
part using an exponent for that support. The modulus can also include both
other classes, since they divide the two complementary entries.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

/-- A squarefree class d for a quotient with prime support inside N.
The two other classes are b and c. -/
structure LiftClass (s N d b c : ℕ) : Prop where
  sq : Squarefree d
  dvd : d ∣ N
  witness : ∃ z : ℕ, 0 < z ∧ (∀ p : ℕ, p.Prime → p ∣ z → p ∣ N) ∧
    2*d*z^2 ≡ 2 [MOD s*b*c]

theorem LiftClass.residue {s N d b c M : ℕ} (col : LiftClass s N d b c)
    (dv : M ∣ s*b*c) : ∃ z : ℕ, 2*d*z^2 ≡ 2 [MOD M] := by
  obtain ⟨z,_,_,e⟩ := col.witness
  exact ⟨z,e.of_dvd dv⟩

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

/-- If the available primes have orders dividing 2h, then the class
itself has order dividing h. This can be stronger than the test for
being a square modulo M. -/
theorem LiftClass.power {s N d b c M h : ℕ} (col : LiftClass s N d b c)
    (dv : M ∣ s*b*c) (odd : M.Coprime 2)
    (period : ∀ p : ℕ, p.Prime → p ∣ N → p^(2*h) ≡ 1 [MOD M]) :
    d^h ≡ 1 [MOD M] := by
  obtain ⟨z,hz,supp,e⟩ := col.witness
  have one : d*z^2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime odd.gcd_eq_one
    rw [←mul_assoc,mul_one]
    exact e.of_dvd dv
  have t := roots (M:=M) (t:=2*h) hz (fun p hp dp => period p hp (supp p hp dp))
  rw [pow_mul] at t
  have a := one.pow h
  rw [mul_pow,one_pow] at a
  simpa using (t.mul_left (d^h)).symm.trans a

private theorem lift_class {s N A d z b c T : ℕ} (hn : 0 < N)
    (pos : 0 < A) (e : z^2*d = A) (sf : Squarefree d)
    (supp : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ N)
    (form : 2*A=2+s*T) (div : b*c ∣ T) : LiftClass s N d b c := by
  refine ⟨sf,?_,z,?_,?_,?_⟩
  · rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff hn.ne']
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd : p ∣ A := e ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (z^2)
    exact pr.mem_primeFactors (supp p pr pd) hn.ne'
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at e
    omega
  · intro p hp dp
    apply supp p hp
    rw [←e]
    exact dvd_mul_of_dvd_left (dvd_pow dp (by decide)) _
  · rw [mul_assoc 2 d,mul_comm d,e,form]
    have t : s*b*c ∣ s*T := by rw [mul_assoc]; exact Nat.mul_dvd_mul_left _ div
    simpa using (Nat.modEq_zero_iff_dvd.mpr t).add_left 2

private theorem separation {a b c d u v m n : ℕ}
    (ns : ¬ IsSquare (a*b*(c*d))) (left : b=a*(u^2*m)) (right : d=c*(v^2*n)) :
    m ≠ n := by
  rintro rfl
  exact ns ⟨a*u*c*v*m,by rw [left,right]; ring⟩

private theorem class_support {X Y d z : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sub : Y.primeFactors ⊆ X.primeFactors) (eq : Y = X*(z^2*d))
    (sf : Squarefree d) : d ∣ X := by
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff hx.ne']
  intro p hp
  apply sub
  apply (Nat.prime_of_mem_primeFactors hp).mem_primeFactors _ hy.ne'
  rw [eq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _) _

theorem lift_classes {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (lo : 2 < s)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ a b c : ℕ, LiftClass s (s+1) a b c ∧ LiftClass s (s-2) b a c ∧
      LiftClass s (s+1) c a b ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧
      a ∣ x ∧ b ∣ x+1 ∧ c ∣ x+2 := by
  obtain ⟨U,l⟩ := l
  obtain ⟨V,m⟩ := m
  obtain ⟨W,r⟩ := r
  have xp : 0 < x := by omega
  obtain ⟨up,wp,cp,supp⟩ := endpoint_support xp lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2 + s*((x+1)*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left xp
    linarith only [e,l]
  have g : 2*W = 2 + s*(x*(x+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have h : 2*V = 2 + s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [e,m]
  have center (p : ℕ) (hp : p.Prime) (dp : p ∣ V) : p ∣ s-2 := by
    have dx : p ∣ x+1 := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+1 by rw [m];exact dvd_mul_of_dvd_right dp _) (by omega)))
    have sub : 2*V+(s-2) = s*(x+1)^2 := by
      have t : s-2+2=s := by omega
      linarith only [h,t]
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dp 2)).mpr
    rw [sub]
    exact dvd_mul_of_dvd_right (dvd_pow dx (by decide)) _
  have vp : 0 < V := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at m
  obtain ⟨u,a,hu,sa⟩ := exists_sq_mul_squarefree U
  obtain ⟨v,b,hv,sb⟩ := exists_sq_mul_squarefree V
  obtain ⟨w,c,hw,sc⟩ := exists_sq_mul_squarefree W
  have ac := (cp.of_dvd_left (show a ∣ U by rw [←hu]; exact dvd_mul_left _ _)).of_dvd_right
    (show c ∣ W by rw [←hw]; exact dvd_mul_left _ _)
  rw [←hu] at l
  rw [←hv] at m
  rw [←hw] at r
  have da : a ∣ x := class_support xp (by omega) (same 0 (by decide)).symm.subset l sa
  have db := class_support (by omega) (by omega) (same 1 (by decide)).symm.subset m sb
  have dc := class_support (by omega) (by omega) (same 2 (by decide)).symm.subset r sc
  exact ⟨a,b,c,
    lift_class (by omega) (by omega) hu sa
      (fun p hp dp => (supp p hp (dvd_mul_of_dvd_left dp W)).1) f (Nat.mul_dvd_mul db dc),
    lift_class (by omega) vp hv sb center h (Nat.mul_dvd_mul da dc),
    lift_class (by omega) (by omega) hw sc
      (fun p hp dp => (supp p hp (dvd_mul_of_dvd_right dp U)).1) g (Nat.mul_dvd_mul da db),
    separation (Overlap.positions xp lt same (i:=0) (j:=1) (by decide) (by decide)) l m,
    separation (Overlap.positions xp lt same (i:=1) (j:=2) (by decide) (by decide)) m r,
    separation (Overlap.positions xp lt same (i:=0) (j:=2) (by decide) (by decide)) l r,
    ac,da,db,dc⟩

#print axioms lift_classes
#print axioms LiftClass.power
end ErdosWoods.Three.Benelux.Shared
