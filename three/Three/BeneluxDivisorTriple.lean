import Three.BeneluxDivisorTwo

/-! # Joint and separate divisors in the odd case -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

/-- Every 5 in the common divisor brings an extra 5. -/
theorem at_five {M T V A s g : ℤ} (tp : 0<T) (par : s%2=1)
    (y : M*T+1=V^2*(T+1)) (v : 2*V=2+s*T)
    (eq : (2*(T+1)+2-s)^2=A*V) (dm : g∣M) (dt : g∣T)
    (da : g∣A-25) (fg : 5∣g) : 5*g∣A-25 := by
  have p : 4*M=4*(s+1)+T*(s*(s+4)+s^2*T) := by
    apply mul_right_cancel₀ tp.ne'
    have c : (T+1)*(2+s*T)^2=4*(M*T+1) := by rw [←v,y];ring
    linarith only [c]
  have u : g∣4*(s+1) := (dvd_add_left
    (dvd_mul_of_dvd_left dt (s*(s+4)+s^2*T))).mp
      (p ▸ dvd_mul_of_dvd_right dm 4)
  have a := fg.trans u
  have b := fg.trans da
  have c := fg.trans dt
  obtain ⟨k,hk⟩ : (2:ℤ)∣s-9 := by omega
  have id : 2*(A-25)=4*(s+1)*k+T*(32-8*s-A*s+8*T) := by
    linarith only [eq,congrArg (fun t : ℤ => t*A) v,congrArg (fun t : ℤ => t*(s+1)) hk]
  have l : 5*g ∣ 2*(A-25) := by
    rw [id,mul_comm 5]
    have e := dvd_mul_of_dvd_left (by omega : (5:ℤ)∣A) s
    exact dvd_add (mul_dvd_mul u (by omega)) (mul_dvd_mul dt (by omega))
  convert dvd_sub (dvd_mul_of_dvd_left l 3) (mul_dvd_mul (dvd_refl 5) da) using 1
  ring

theorem divisor_data {x y U V W s : ℕ} {A : ℤ}
    (hx : 0<x) (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (m : y+1=(x+1)*V) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1)
    (eq : (2*((x:ℤ)+1)^2+2-s)^2=A*V) :
    let g : ℤ := ↑((U*W).gcd (x*(x+2)))
    A%8=1 ∧ g∣A-25 ∧ (s%4=1 → 4*g∣A-25) ∧
    (2*g∣A-25 ↔ s%8≠7 ∨ 2*g∣(x:ℤ)*(x+2)) ∧ (5∣g → 5*g∣A-25) := by
  let T := x*(x+2)
  let M := U*W
  let g := M.gcd T
  have tp : 0<T := by unfold T;positivity
  have d : 16 ∣ T := sixteen_endpoints hx lt same ⟨V,m⟩ gap par
  have vt : 2*V=2+s*T := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    unfold T
    linarith only [m,gap,Nat.sub_add_cancel lt.le]
  have me : M*T+1=V^2*(T+1) := by
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    have tx : T+1=(x+1)^2 := by unfold T;ring
    calc
      _ = (y+1)^2 := by unfold M T; linarith only [p]
      _ = _ := by rw [m,tx];ring
  have et : (2*((T:ℤ)+1)+2-s)^2=A*V := by
    rw [show (T:ℤ)+1=((x:ℤ)+1)^2 by unfold T;push_cast;ring];exact eq
  have dm : (g:ℤ)∣M := by exact_mod_cast Nat.gcd_dvd_left M T
  have dt : (g:ℤ)∣T := by exact_mod_cast Nat.gcd_dvd_right M T
  zify at tp d par vt me
  obtain ⟨a,b,c⟩ := odd_common tp d par me vt et dm dt
  refine ⟨parameter_mod_eight d par vt et,a,fun h => b (by exact_mod_cast h),?_,
    at_five tp par me vt et dm dt a⟩
  rw [show (x:ℤ)*(x+2)=(T:ℤ) by unfold T;push_cast;rfl]
  exact c.trans (or_congr (by omega) Iff.rfl)

theorem separate_divisor {x y U V W s : ℕ} {A : ℤ}
    (hx : 0<x) (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (m : y+1=(x+1)*V) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1)
    (eq : (2*((x:ℤ)+1)^2+2-s)^2=A*V) :
    2*(U.gcd x:ℤ)*(W.gcd (x+2):ℤ) ∣ A-25 := by
  let G := U.gcd x * W.gcd (x+2)
  have dm : G∣U*W := Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have dt : G∣x*(x+2) := Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have t := sixteen_endpoints hx lt same ⟨V,m⟩ gap par
  have even : 2 ∣ x := by
    have z := Nat.prime_two.dvd_mul.mp ((by decide : 2∣16).trans t)
    omega
  have cp := (Shared.endpoint_support hx lt (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset l r gap).2.2.1
  have q : 2*G ∣ x*(x+2) := by
    by_cases h : 2∣U
    · have co := cp.of_dvd_left h
      have a := (co.of_dvd_right (Nat.gcd_dvd_left W (x+2))).mul_dvd_of_dvd_of_dvd
        (by omega : 2 ∣ x+2) (Nat.gcd_dvd_right _ _)
      unfold G
      rw [mul_left_comm]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) a
    have co := Nat.prime_two.coprime_iff_not_dvd.mpr h
    have a := (co.of_dvd_right (Nat.gcd_dvd_left U x)).mul_dvd_of_dvd_of_dvd even
      (Nat.gcd_dvd_right _ _)
    unfold G
    rw [←mul_assoc]
    exact Nat.mul_dvd_mul a (Nat.gcd_dvd_right _ _)
  let g := (U*W).gcd (x*(x+2))
  have t0 : G ∣ g := Nat.dvd_gcd dm dt
  obtain ⟨_,a,_,b,_⟩ := divisor_data hx lt same l m r gap par eq
  rw [mul_assoc,show (U.gcd x:ℤ)*(W.gcd (x+2):ℤ)=(G:ℤ) by unfold G;push_cast;rfl]
  obtain ⟨k,hk⟩ := t0
  obtain ⟨j,hj⟩ := (show g∣x*(x+2) from Nat.gcd_dvd_right _ _)
  have gp := Nat.pos_of_dvd_of_pos dt (show 0<x*(x+2) by positivity)
  have d : 2 ∣ k*j := by
    rw [hj,hk,mul_assoc,mul_comm 2] at q
    exact Nat.dvd_of_mul_dvd_mul_left gp q
  rcases Nat.prime_two.dvd_mul.mp d with e|e
  · have t1 : 2*G ∣ g := by rw [hk,mul_comm 2];exact Nat.mul_dvd_mul_left G e
    exact dvd_trans (by exact_mod_cast t1 : 2*(G:ℤ)∣(g:ℤ)) a
  have t2 : 2*g ∣ x*(x+2) := by rw [hj,mul_comm 2];exact Nat.mul_dvd_mul_left g e
  have t3 : 2*G ∣ 2*g := Nat.mul_dvd_mul_left 2 ⟨k,hk⟩
  exact dvd_trans (by exact_mod_cast t3 : 2*(G:ℤ)∣2*(g:ℤ)) (b.mpr (.inr (by exact_mod_cast t2)))

end ErdosWoods.Three.Benelux.Dividing.Nine
