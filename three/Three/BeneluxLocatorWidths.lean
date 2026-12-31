import Three.BeneluxLocatorQuotient
import Three.BeneluxQuarticLarge

/-! # Lower bounds on the two complementary quotients -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {D δ a A h R N : ℕ}

theorem accepted (ap : 0<a) (np : 0<N) (dn : D^4∣N) (hn : N+δ=h)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    reject D δ a A=false := by
  have p : 0<A := Nat.pos_of_mul_pos_left (rel ▸ (by positivity : 0<(a+δ^3*D)^4))
  have u : R=N*a+δ*(a+δ^3*D) := by rw [eq,←hn];ring
  have w : R-δ*(a+δ^3*D)=N*a := by omega
  have gt : δ*(a+δ^3*D)<R := by have := Nat.mul_pos np ap;omega
  have high : Nat.ble R (δ*(a+δ^3*D))=false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq];exact gt.not_ge
  have nz : Nat.beq A 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  change (Nat.beq A 0 || !Nat.beq ((a+δ^3*D)^4%A) 0 ||
    Nat.ble ((a+δ^3*D)^4/A) (δ*(a+δ^3*D)) ||
    !Nat.beq ((((a+δ^3*D)^4/A)-δ*(a+δ^3*D))%(a*D^4)) 0 ||
    !Nat.beq (Nat.gcd a (δ^4*D)) 1) = false
  have d : a*D^4∣N*a := by rw [mul_comm N];exact Nat.mul_dvd_mul (dvd_refl _) dn
  rw [nz,rel,Nat.mul_div_cancel _ p,Nat.mul_mod_left,high,w,Nat.mod_eq_zero_of_dvd d,
    ca.gcd_eq_one]
  rfl

theorem wide (lo : 3≤D) (up : D<96) (choice : δ=1 ∨ δ=2) (ap : 0<a)
    (np : 0<N) (dn : D^4∣N) (hn : N+δ=h) (large : D^5≤h)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    4*(δ^3*D)≤a := by
  by_contra! bad
  have both := in_below (i:=D-3) shortChecked (by omega)
  change (short (D-3+3) 1 && short (D-3+3) 2)=true at both
  rw [Nat.sub_add_cancel lo,Bool.and_eq_true] at both
  have c : short D δ=true := by rcases choice with rfl|rfl;exact both.1;exact both.2
  unfold short at c
  have row : shortRow D δ a=true := by
    have r := in_below (i:=a-1) c (show a-1<4*δ^3*D by rw [mul_assoc];omega)
    rwa [show Nat.succ (a-1)=a by omega] at r
  have low : D^5*a^2*(A/a)≤(a+δ^3*D)^4 := by
    calc
      _ = D^5*a*(a*(A/a)) := by ring
      _ ≤ R*A := Nat.mul_le_mul ((Nat.mul_le_mul_right a large).trans (by omega))
        (Nat.mul_div_le _ _)
      _ = _ := rel.symm
  have lt := (Nat.le_div_iff_mul_le (show 0<D^5*a^2 by positivity)).mpr
    (by rw [mul_comm];exact low : A/a*(D^5*a^2)≤(a+δ^3*D)^4)
  have hit := in_below (i:=A/a) row (Nat.lt_succ_of_le lt)
  change reject D δ a (δ^8*D^3%a + A/a*a)=true at hit
  rw [←(show A%a=δ^8*D^3%a from second_residue eq rel ca),mul_comm (A/a),Nat.mod_add_div,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

private theorem blocked (lo : 3≤D) (up : D<35) : ∃ b : ℕ, b≤D ∧ D<b+4 ∧ lowBlock b=true := by
  by_cases h0 : D<7
  · exact ⟨3,by omega,by omega,block3⟩
  by_cases h1 : D<11
  · exact ⟨7,by omega,by omega,block7⟩
  by_cases h2 : D<15
  · exact ⟨11,by omega,by omega,block11⟩
  by_cases h3 : D<19
  · exact ⟨15,by omega,by omega,block15⟩
  by_cases h4 : D<23
  · exact ⟨19,by omega,by omega,block19⟩
  by_cases h5 : D<27
  · exact ⟨23,by omega,by omega,block23⟩
  by_cases h6 : D<31
  · exact ⟨27,by omega,by omega,block27⟩
  exact ⟨31,by omega,by omega,block31⟩

theorem tall (lo : 3≤D) (up : D<35) (choice : δ=1 ∨ δ=2) (ap : 0<a)
    (np : 0<N) (dn : D^4∣N) (hn : N+δ=h) (small : h<100000000)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    a≤A := by
  by_contra! lt
  have b : a≤2^(9+5) := by
    by_contra! high
    have hh : h+1≤a^2 := by
      have w := Nat.pow_le_pow_left (show 16384≤a by omega) 2
      omega
    have upper : R≤a^3 := by
      have q : δ^4*D≤a := by
        have z := Nat.mul_le_mul (Nat.pow_le_pow_left (show δ≤2 by omega) 4) (show D≤35 by omega)
        omega
      exact (show R≤(h+1)*a by rw [add_mul,one_mul];omega).trans
        (by rw [pow_succ a 2];exact Nat.mul_le_mul_right a hh)
    exact (Nat.pow_le_pow_left (show a≤a+δ^3*D by omega) 4).not_gt
      (by rw [rel,pow_succ];exact Nat.mul_lt_mul_of_le_of_lt upper lt (by positivity))
  obtain ⟨m,l,u,c⟩ := blocked lo up
  have block := in_below (i:=D-m) c (by omega)
  change (scan (low (m+(D-m)) 1) 1 1 9 && scan (low (m+(D-m)) 2) 1 1 9)=true at block
  rw [Nat.add_sub_of_le l,Bool.and_eq_true] at block
  have run : scan (low D δ) 1 1 9=true := by
    rcases choice with rfl|rfl;exact block.1;exact block.2
  have hit := at_center run ap b
  change reject D δ a (δ^8*D^3%a)=true at hit
  rw [←(show A%a=δ^8*D^3%a from second_residue eq rel ca),Nat.mod_eq_of_lt lt,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

#print axioms wide
#print axioms tall
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
