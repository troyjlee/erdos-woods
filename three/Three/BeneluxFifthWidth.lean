import Three.BeneluxFifthRow
import Three.BeneluxQuarticLarge

/-! # Validity of the two tests when D³ divides the normalized gap -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
variable {D δ a A h R N : ℕ}

private theorem accepted (ap : 0<a) (np : 0<N) (dn : D^3∣N) (hn : N+δ=h)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    rejectA D δ a A=false := by
  have p : 0<A := Nat.pos_of_mul_pos_left (rel ▸ (by positivity : 0<(a+δ^3*D)^4))
  have u : R*A=N*(a*A)+δ*(a+δ^3*D)*A := by rw [eq,←hn];ring
  have gt : δ*(a+δ^3*D)*A<R*A := by rw [u];exact Nat.lt_add_of_pos_left (by positivity)
  have high : Nat.ble (R*A) (δ*(a+δ^3*D)*A)=false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq];exact gt.not_ge
  have nz : Nat.beq A 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  change (Nat.beq A 0 || Nat.ble ((a+δ^3*D)^4) (δ*(a+δ^3*D)*A) ||
    !Nat.beq (Nat.gcd a (δ^4*D)) 1 ||
    !Nat.beq (((a+δ^3*D)^4-δ*(a+δ^3*D)*A)%(a*A*D^3)) 0)=false
  have d : a*A*D^3∣N*(a*A) := by rw [mul_comm N];exact Nat.mul_dvd_mul (dvd_refl _) dn
  rw [nz,rel,high,ca.gcd_eq_one,u,Nat.add_sub_cancel,Nat.mod_eq_zero_of_dvd d]
  rfl

theorem wide (dp : 0<D) (up : D<256) (cases : 8∣D ∨ 27∣D) (choice : δ=1 ∨ δ=2)
    (ap : 0<a) (np : 0<N) (dn : D^3∣N) (hn : N+δ=h) (large : 2*D^4≤h)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    4*(δ^3*D)≤a := by
  by_contra! bad
  have both : first D=true := by
    rcases cases with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact in_below (i:=i) firstEight (by omega)
    · exact in_below (i:=i) firstCube (by omega)
  rw [first,Bool.and_eq_true] at both
  have c : narrow D δ=true := by rcases choice with rfl|rfl;exact both.1;exact both.2
  unfold narrow at c
  have row : smallRow D δ a=true := by
    have r := in_below (i:=a-1) c (show a-1<4*δ^3*D by rw [mul_assoc];omega)
    rwa [show Nat.succ (a-1)=a by omega] at r
  have low : 2*D^4*a^2*(A/a)≤(a+δ^3*D)^4 := by
    calc
      _ = 2*D^4*a*(a*(A/a)) := by ring
      _ ≤ R*A := Nat.mul_le_mul ((Nat.mul_le_mul_right a large).trans (by omega))
        (Nat.mul_div_le _ _)
      _ = _ := rel.symm
  have lt := (Nat.le_div_iff_mul_le (show 0<2*D^4*a^2 by positivity)).mpr
    (by rw [mul_comm];exact low : A/a*(2*D^4*a^2)≤(a+δ^3*D)^4)
  have hit := in_below (i:=A/a) row (Nat.lt_succ_of_le lt)
  change rejectA D δ a (δ^8*D^3%a + A/a*a)=true at hit
  rw [←(show A%a=δ^8*D^3%a from second_residue eq rel ca),mul_comm (A/a),Nat.mod_add_div,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

theorem tall (dp : 0<D) (up : D<72) (eight : 8∣D) (ap : 0<a)
    (np : 0<N) (dn : D^3∣N) (hn : N+1=h) (small : h<2^27)
    (eq : R=h*a+1^4*D) (rel : (a+1^3*D)^4=R*A) (ca : a.Coprime (1^4*D)) :
    a≤A := by
  by_contra! lt
  have b : a≤2^(9+5) := by
    by_contra! high
    have hh : h+1≤a^2 := by
      have w := Nat.pow_le_pow_left (show 16384≤a by omega) 2
      omega
    have upper : R≤a^3 := by
      simp only [one_pow,one_mul] at eq
      exact (show R≤(h+1)*a by rw [add_mul,one_mul];omega).trans
        (by rw [pow_succ a 2];exact Nat.mul_le_mul_right a hh)
    exact (Nat.pow_le_pow_left (show a≤a+1^3*D by omega) 4).not_gt
      (by rw [rel,pow_succ];exact Nat.mul_lt_mul_of_le_of_lt upper lt (by positivity))
  have run : scan (little D) 1 1 9=true := by
    obtain ⟨i,rfl⟩ := eight
    have u := in_below (i:=i-1) secondEight (by omega)
    rwa [show i-1+1=i by omega] at u
  have hit := at_center run ap b
  change rejectA D 1 a (1^8*D^3%a)=true at hit
  rw [←(show A%a=1^8*D^3%a from second_residue eq rel ca),Nat.mod_eq_of_lt lt,
    accepted ap np dn hn eq rel ca] at hit
  contradiction

#print axioms wide
#print axioms tall
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
