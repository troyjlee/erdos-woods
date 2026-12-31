import Three.BeneluxTenCoverage
import Three.BeneluxQuarticLarge

/-! # Recovering the complementary quotient modulo aZ² -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
variable {D b a A δ R h N : ℕ}

private theorem common (bd : b∣D) (ca : a.Coprime (δ^4*D)) :
    (a*(b*D)^2).Coprime (a+δ^3*D) := by
  have t : a.Coprime (δ^3*D) := ca.of_dvd_right
    (Nat.mul_dvd_mul (pow_dvd_pow _ (by decide)) (dvd_refl _))
  have da : D.Coprime a := (ca.of_dvd_right (dvd_mul_left D _)).symm
  have u : D.Coprime (a+δ^3*D) := by
    have c : a+δ^3*D≡a [MOD D] := by simp [Nat.ModEq]
    exact (Nat.coprime_iff_gcd_eq_one.mpr (c.gcd_eq.trans da.symm.gcd_eq_one)).symm
  have w : a.Coprime (a+δ^3*D) := by rw [Nat.coprime_self_add_right];exact t
  exact w.mul_left (((u.of_dvd_left bd).mul_left u).pow_left _)

private theorem recover (dn : (b*D)^2∣N) (bd : b∣D)
    (hn : N+δ=h) (eq : R=h*a+δ^4*D)
    (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D)) :
    δ*A ≡ (a+δ^3*D)^3 [MOD a*(b*D)^2] := by
  let u := a+δ^3*D
  have c : R ≡ δ*u [MOD a*(b*D)^2] := by
    rw [show R=a*N+δ*u by unfold u;rw [eq,←hn];ring]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
      (Nat.mul_dvd_mul (dvd_refl a) dn)).add_right (δ*u)
  apply Nat.ModEq.cancel_left_of_coprime (common bd ca).gcd_eq_one
  calc
    u*(δ*A) = δ*u*A := by ring
    _ ≡ R*A [MOD a*(b*D)^2] := c.symm.mul_right A
    _ = u*u^3 := by unfold u;rw [←rel];ring

private theorem accepted (ap : 0<a) (np : 0<N) (pos : 0<δ) (dn : (b*D)^2∣N)
    (hn : N+δ=h) (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) :
    reject δ (a+δ^3*D) (a*(b*D)^2) (δ*A)=false := by
  have p : 0<A := Nat.pos_of_mul_pos_left (rel ▸ (by positivity : 0<(a+δ^3*D)^4))
  let u := a+δ^3*D
  have e : R=a*N+δ*u := by unfold u;rw [eq,←hn];ring
  have f : δ*u^4=R*(δ*A) := by unfold u;rw [rel];ring
  have rp : 0<δ*A := by positivity
  have high : Nat.ble R (δ*u)=false := by
    rw [Bool.eq_false_iff,Ne,Nat.ble_eq]
    exact (show δ*u<R by rw [e];exact Nat.lt_add_of_pos_left (by positivity)).not_ge
  have nz : Nat.beq (δ*A) 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  change (Nat.beq (δ*A) 0 || !Nat.beq ((δ*A)%δ) 0 || !Nat.beq ((δ*u^4)%(δ*A)) 0 ||
    Nat.ble (δ*u^4/(δ*A)) (δ*u) ||
      !Nat.beq (((δ*u^4/(δ*A))-δ*u)%(a*(b*D)^2)) 0)=false
  rw [nz,f,Nat.mul_div_cancel _ rp,Nat.mul_mod_left,Nat.mul_mod_right,high,
    e,Nat.add_sub_cancel,Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul (dvd_refl a) dn)]
  rfl

theorem wide (dp : 0<D) (bd : b∣D) (ap : 0<a) (np : 0<N) (pos : 0<δ)
    (dn : (b*D)^2∣N) (hn : N+δ=h) (eq : R=h*a+δ^4*D)
    (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D))
    (ok : first D b δ=true) : 4*(δ^3*D)≤a := by
  by_contra! bad
  have page := in_below (i:=(a-1)/32) ok (by change (a-1)/32<4*(δ^3*D)/32+1;omega)
  change scan (small D b δ) 1 (32*((a-1)/32)+1) 0=true at page
  have test : small D b δ a=true := cover (i:=(a-1)%32) page (by omega) (by omega)
  let m := a*(b*D)^2
  let k := δ*A/m
  have bp := Nat.pos_of_dvd_of_pos bd dp
  have mp : 0<m := by unfold m;positivity
  have mr : m≤R := by
    have h1 := Nat.le_of_dvd np dn
    unfold m
    exact (Nat.mul_le_mul_left _ (show (b*D)^2≤h by omega)).trans
      (by rw [mul_comm];omega)
  have low : k*m^2≤δ*(a+δ^3*D)^4 := by
    calc
      _ = (m*(δ*A/m))*m := by unfold k;ring
      _ ≤ δ*A*R := Nat.mul_le_mul (Nat.mul_div_le _ _) mr
      _ = _ := by rw [rel];ring
  have lt := (Nat.le_div_iff_mul_le (show 0<m^2 by positivity)).mpr low
  change (!Nat.beq (Nat.gcd a (δ^4*D)) 1 ||
    below (fun i => reject δ (a+δ^3*D) m ((a+δ^3*D)^3%m + m*i))
      (δ*(a+δ^3*D)^4/m^2+1))=true at test
  rw [ca.gcd_eq_one] at test
  have hit := in_below (i:=k) (f:=fun i => reject δ (a+δ^3*D) m
      ((a+δ^3*D)^3%m + m*i)) (k:=δ*(a+δ^3*D)^4/m^2+1) test (Nat.lt_succ_of_le lt)
  have id : (a+δ^3*D)^3%m + m*k=δ*A := by
    rw [←(show δ*A%m=(a+δ^3*D)^3%m from recover dn bd hn eq rel ca)]
    exact Nat.mod_add_div _ _
  rw [id,accepted ap np pos dn hn eq rel] at hit
  contradiction

theorem tall (up : D≤2500) (ap : 0<a) (np : 0<N) (pos : 0<δ) (sm : δ≤2)
    (dn : (b*D)^2∣N) (hn : N+δ=h) (small : h<2^30)
    (eq : R=h*a+δ^4*D) (rel : (a+δ^3*D)^4=R*A) (ca : a.Coprime (δ^4*D))
    (ok : second D b δ=true) : a≤A := by
  by_contra! lt
  have count : a≤2^(10+5) := by
    by_contra! high
    have hh : h+2≤a^2 := by
      have w := Nat.pow_le_pow_left (show 32769≤a by omega) 2
      omega
    have upper : R≤a^3 := by
      have q := Nat.mul_le_mul (Nat.pow_le_pow_left sm 4) up
      exact (show R≤(h+2)*a by rw [add_mul];omega).trans
        (by rw [pow_succ a 2];exact Nat.mul_le_mul_right a hh)
    exact (Nat.pow_le_pow_left (show a≤a+δ^3*D by omega) 4).not_gt
      (by rw [rel,pow_succ];exact Nat.mul_lt_mul_of_le_of_lt upper lt (by positivity))
  have hit := at_center (f:=tiny D b δ) ok ap count
  change (!Nat.beq (Nat.gcd a (δ^4*D)) 1 ||
    reject δ (a+δ^3*D) (a*(b*D)^2) (δ*(δ^8*D^3%a)))=true at hit
  rw [ca.gcd_eq_one,←(show A%a=δ^8*D^3%a from second_residue eq rel ca),
    Nat.mod_eq_of_lt lt,accepted ap np pos dn hn eq rel] at hit
  contradiction

#print axioms wide
#print axioms tall
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
