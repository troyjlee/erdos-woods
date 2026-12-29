import Three.BeneluxNextHeight
import Three.BeneluxTightCross
import Three.BeneluxTightFilter

/-!
# Necessary quotient conditions at reverse exponent 43

We derive the necessary conditions for the square and cube
quotients from the divisibilities at the three positions.
-/
set_option autoImplicit false
set_option exponentiation.threshold 13918680
namespace ErdosWoods.Three.Benelux.Search43

set_option maxHeartbeats 2400000

private theorem cost {x y R w b : ℕ} (hx : 0 < x)
    (joint : x^154680*R^w < 2^3264000*y^123240)
    (low : y^4 ≤ 2^7*x^5) (budget : 3264000*4+7*123240 ≤ b*(w*4)) :
    R < 2^b := by
  by_contra! ge
  apply (Nat.pow_lt_pow_left joint (by decide : 4 ≠ 0)).not_ge
  calc
    _ = (2^3264000)^4*(y^4)^123240 := by rw [mul_pow,Nat.pow_right_comm y]
    _ ≤ (2^3264000)^4*(2^7*x^5)^123240 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = 2^(3264000*4+7*123240)*x^(5*123240) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
    _ ≤ (2^b)^(w*4)*x^(154680*4) := Nat.mul_le_mul
      (by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) budget)
      (Nat.pow_le_pow_right hx (by decide))
    _ ≤ R^(w*4)*x^(154680*4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ge _)
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm]

theorem square_limits {x y K R B : ℕ} (hx : 0 < x) (hy : 0 < y) (pos : 0 < R)
    (joint : x^154680*R^38400 < 2^3264000*y^123240)
    (cap : y*K ≤ (2*x)^2) (low : y^4 ≤ 2^7*x^5) (ceiling : y < 2^1027)
    (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11)
    (identity : B^85 = K^1*R^2) :
    B ≤ 232 ∧ K < 2^654 ∧
      (K*R^8 < 2^710 ∨ (K < 2^193 ∧ R < 2^91)) := by
  have tall : y^1 ≤ 2^1027*x^0 := by simpa using ceiling.le
  have top : K < 2^654 := by
    have t := Tight.sieve (c:=77340) (H:=654) (m:=0) hx hy pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [pow_zero,mul_one] using t
  rcases split with small|high
  · have floor : y^1 ≤ 2^250*x^0 := by simpa using small.le
    have t := Tight.sieve (c:=77340) (H:=193) (m:=0) hx hy pos joint cap floor
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a : K < 2^193 := by simpa only [pow_zero,mul_one] using t
    have b : R < 2^91 := cost hx joint low (by decide)
    refine ⟨?_,top,.inr ⟨a,b⟩⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 85 ≠ 0)).mp
    rw [identity]
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left a.le _) (Nat.pow_le_pow_left b.le _))
      (by decide)
  · have h : K*R^8 < 2^710 := Tight.sieve (c:=4800) hx hy pos joint cap high
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_,top,.inl h⟩
    by_contra! gt
    have bad := Nat.pow_le_pow_left (by omega : 233 ≤ B) 340
    have eq : B^340 = K^3*(K*R^8) := by
      rw [show 340=85*4 by decide,pow_mul,identity]; ring
    rw [eq] at bad
    have le := bad.trans (Nat.mul_le_mul (Nat.pow_le_pow_left top.le _) h.le)
    exact (by decide : ¬ (233:ℕ)^340 ≤ (2^654)^3*2^710) le

theorem cube_limits {x y L S B : ℕ} (hx : 0 < x) (hy : 0 < y) (pos : 0 < S)
    (joint : x^154680*S^25500 < 2^3264000*y^123240)
    (cap : y*L ≤ (2*x)^3) (low : y^4 ≤ 2^7*x^5) (ceiling : y < 2^1027)
    (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11)
    (identity : B^128 = L^2*S^3) :
    B ≤ 12460900 ∧ L < 2^1495 ∧
      (L*S^12 < 2^1603 ∨ (L < 2^414 ∧ S < 2^137)) := by
  have tall : y^1 ≤ 2^1027*x^0 := by simpa using ceiling.le
  have top : L < 2^1495 := by
    have t := Tight.sieve (c:=51560) (H:=1495) (m:=0) hx hy pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [pow_zero,mul_one] using t
  rcases split with small|high
  · have floor : y^1 ≤ 2^250*x^0 := by simpa using small.le
    have t := Tight.sieve (c:=51560) (H:=414) (m:=0) hx hy pos joint cap floor
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have a : L < 2^414 := by simpa only [pow_zero,mul_one] using t
    have b : S < 2^137 := cost hx joint low (by decide)
    refine ⟨?_,top,.inr ⟨a,b⟩⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [identity]
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left a.le _) (Nat.pow_le_pow_left b.le _))
      (by decide)
  · have h : L*S^12 < 2^1603 := Tight.sieve (c:=2125) hx hy pos joint cap high
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_,top,.inl h⟩
    by_contra! gt
    have bad := Nat.pow_le_pow_left (by omega : 12460901 ≤ B) 512
    have eq : B^512 = L^7*(L*S^12) := by
      rw [show 512=128*4 by decide,pow_mul,identity]; ring
    rw [eq] at bad
    have le := bad.trans (Nat.mul_le_mul (Nat.pow_le_pow_left top.le _) h.le)
    exact (by decide : ¬ (12460901:ℕ)^512 ≤ (2^1495)^7*2^1603) le

/- The decomposition works for every reverse exponent n+2. -/
structure Form (X Y e n A r D I : ℕ) : Prop where
  wide : 2 ≤ A
  pr : 0 < r
  pd : 0 < D
  pi : 0 < I
  ar : A ∣ r
  div : D ∣ A^n
  split : A^(n+1) = r*D
  hit : A*r ∣ X
  ay : A ∣ Y
  quotient : X^e = Y*(A^(e-1)*r^e*I)

private theorem reduced {X Y m : ℕ} (hx : 0 < X) (_hy : 0 < Y)
    (cap : Y ∣ X^(m+1)) :
    Y / X.gcd Y ∣ (X.gcd Y)^m := by
  let g := X.gcd Y
  have pl : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hi : g*(Y/g) ∣ g*g^m := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y),←pow_succ',←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd cap (dvd_pow_self _ (by omega))
  exact Nat.dvd_of_mul_dvd_mul_left pl hi

private theorem form_exact {X Y e n : ℕ} (hx : 0 < X) (hy : 0 < Y) (he : 1 ≤ e)
    (cap : Y ∣ X^e) (back : X ∣ Y^(n+2)) (miss : ¬ X ∣ Y) : ∃ A r D I, Form X Y e n A r D I ∧
      (X.gcd Y)^(e*(n+2)-1) = X^(e-1)*Y^(n+1)*(D^(e-1)*I^(n+1)) := by
  let g := X.gcd Y
  let r := X/g
  let s := Y/g
  let A := g.gcd r
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gr : g*r=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have gs : g*s=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have pr : 0 < r := Nat.pos_of_dvd_of_pos (by rw [←gr]; exact dvd_mul_left _ _) hx
  have ag : A ∣ g := Nat.gcd_dvd_left _ _
  have ar : A ∣ r := Nat.gcd_dvd_right _ _
  have pa : 0 < A := Nat.gcd_pos_of_pos_left _ pg
  have da : r ∣ A^(n+1) := by
    unfold A
    rw [←Nat.pow_gcd_pow]
    apply Nat.dvd_gcd _ (dvd_pow_self _ (by omega))
    simpa only [Nat.gcd_comm Y X] using reduced hy hx (m:=(n+1)) back
  have large : 2 ≤ A := by
    by_contra! bad
    have eq : r=1 := Nat.eq_one_of_dvd_one (by simpa [show A=1 by omega] using da)
    apply miss
    rw [←gr,eq,mul_one,←gs]
    exact dvd_mul_right _ _
  obtain ⟨D,hD⟩ := da
  have pd : 0 < D := Nat.pos_of_dvd_of_pos
    (show D ∣ A^(n+1) by rw [hD];exact dvd_mul_left _ _) (Nat.pow_pos pa)
  have previous : D ∣ A^n := by
    apply Nat.dvd_of_mul_dvd_mul_left pa
    rw [←pow_succ',hD]
    exact Nat.mul_dvd_mul ar dvd_rfl
  have sd : s ∣ g^(e-1) := reduced hx hy (by rwa [Nat.sub_add_cancel he])
  have both : A^(e-1)*s ∣ g^(e-1) := by
    have cop : r.Coprime s := Nat.coprime_div_gcd_div_gcd pg
    exact ((cop.of_dvd_left ar).pow_left _).mul_dvd_of_dvd_of_dvd
      (pow_dvd_pow_of_dvd ag _) sd
  obtain ⟨I,hI⟩ := both
  have pi : 0 < I := Nat.pos_of_dvd_of_pos
    (show I ∣ g^(e-1) by rw [hI];exact dvd_mul_left _ _) (Nat.pow_pos pg)
  have ident : X^(e-1)*Y^(n+1)*(D^(e-1)*I^(n+1)) = g^(e*(n+2)-1) := by
    calc
      _ = g^(e-1)*g^(n+1)*(r*D)^(e-1)*s^(n+1)*I^(n+1) := by
        rw [←gr,←gs,mul_pow,mul_pow,mul_pow]; ring
      _ = g^(e-1)*g^(n+1)*(A^(e-1)*s*I)^(n+1) := by
        rw [←hD,Nat.pow_right_comm A, mul_pow, mul_pow]; ring
      _ = _ := by
        rw [←hI,←pow_mul,←pow_add,←pow_add]
        congr 1
        apply Nat.eq_sub_of_add_eq
        have h := congrArg (fun a => a*(n+1)) (Nat.sub_add_cancel he)
        nlinarith only [h, Nat.sub_add_cancel he]
  refine ⟨A,r,D,I,⟨large,pr,pd,pi,ar,previous,hD,?_,ag.trans (Nat.gcd_dvd_right X Y),?_⟩,ident.symm⟩
  · rw [←gr]; exact Nat.mul_dvd_mul ag dvd_rfl
  · calc
      X^e = g*g^(e-1)*r^e := by rw [←gr,mul_pow,←pow_succ',Nat.sub_add_cancel he]
      _ = _ := by rw [hI,←gs];ac_rfl

private theorem factor {x y i e w R : ℕ}
    (scale : (e*43-1)*w = 3264000)
    (eq : ((x+i).gcd (y+i))^(e*43-1) = (x+i)^(e-1)*(y+i)^42*R) :
    x^((e-1)*w)*y^(42*w)*R^w ≤ ((x+i).gcd (y+i))^3264000 := by
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←scale,pow_mul _ (e*43-1),eq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))) _

private theorem both {x y i j k R S : ℕ} (hx : 0 < x)
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y)
    (a : ((x+i).gcd (y+i))^(2*43-1) = (x+i)^(2-1)*(y+i)^42*R)
    (b : ((x+j).gcd (y+j))^(3*43-1) = (x+j)^(3-1)*(y+j)^42*S)
    (c : (x+k)^6*(y+k)^42 ∣ ((x+k).gcd (y+k))^(7*43-1)) :
    x^154680*y^3140760*(R^38400*S^25500) < 2^3264000*y^3264000 := by
  obtain ⟨T,eq⟩ := c
  have pt : 0 < T := Nat.pos_of_dvd_of_pos
    (show T ∣ ((x+k).gcd (y+k))^(7*43-1) by rw [eq]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  have u := factor (e:=2) (w:=38400) (by decide) a
  have v := factor (e:=3) (w:=25500) (by decide) b
  have z := factor (e:=7) (w:=10880) (by decide) eq
  have z' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pt)).trans z
  have uv := Nat.mul_le_mul u v
  rw [mul_mul_mul_comm,mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at uv
  have h := Nat.mul_le_mul uv z'
  rw [←mul_pow,←mul_pow] at h
  rw [mul_right_comm _ (R^38400*S^25500),mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at h
  rw [←mul_pow]
  exact h.trans_lt (Nat.pow_lt_pow_left small (by decide))

/-- Both residuals can be kept simultaneously after division by the common height. -/
theorem joint_trade {x y i j k R S : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (seven : y+k ∣ (x+k)^7) (reverse : x+k ∣ (y+k)^43)
    (hR : ((x+i).gcd (y+i))^85 = (x+i)^1*(y+i)^42*R)
    (hS : ((x+j).gcd (y+j))^128 = (x+j)^2*(y+j)^42*S) :
    x^154680*(R^38400*S^25500) < 2^3264000*y^123240 := by
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) (n:=3140760))).mp
  rw [mul_assoc (2^3264000),←pow_add,mul_right_comm]
  exact both hx (Tight.product hx lt hi hj hk ij jk ik) hR hS
    (joint_power (by decide) (by decide) seven reverse)

/-- Both residual identities and their joint cost are available for comparing the rows. -/
theorem joint_boxes {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) :
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A ≤ 232 ∧ 2 ≤ C ∧ C ≤ 3530 ∧ 0 < I ∧ 0 < J ∧
      D ∣ A^41 ∧ E ∣ C^41 ∧
      K = A*(A^42/D)^2*I ∧ L = C^2*(C^42/E)^3*J ∧
      (x+i)^2 = (y+i)*K ∧ (x+j)^3 = (y+j)*L ∧
      2^47 ≤ K ∧ K < 2^654 ∧ 2^114 ≤ L ∧ L < 2^1495 ∧
      (K*(D*I^42)^8 < 2^710 ∨ (K < 2^193 ∧ D*I^42 < 2^91)) ∧
      (L*(E^2*J^42)^12 < 2^1603 ∨ (L < 2^414 ∧ E^2*J^42 < 2^137)) ∧
      x^154680*((D*I^42)^38400*(E^2*J^42)^25500) < 2^3264000*y^123240 ∧
      (A*I)^85 = K*(D*I^42)^2 ∧ (C^2*J)^128 = L^2*(E^2*J^42)^3 ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ (L/K+7) % (A*(A^42/D)) ≤ 14 := by
  obtain ⟨high,_,miss,drop,_⟩ := Tight.height hx lt same hi hj hk ij jk ik sq cube seven
  have top := Next.ceiling_43 hx lt hi hj hk ij jk ik sq cube seven back
  have split := Tight.uniform_height hx lt hi hj ij sq cube
  have low := Tight.square_cube_sharp hx lt high.le hi hj ij sq cube
  obtain ⟨A,r,D,I,u,hR⟩ := form_exact (n:=41) (by omega) (by omega) (by decide) sq back.1 miss
  obtain ⟨C,t,E,J,v,hS⟩ := form_exact (n:=41) (by omega) (by omega) (by decide) cube back.2.1 drop
  have both := joint_trade hx lt hi hj hk ij jk ik seven back.2.2 hR hS
  change x^154680*((D^1*I^42)^38400*(E^2*J^42)^25500) < 2^3264000*y^123240 at both
  rw [pow_one] at both
  have pr : 0 < D*I^42 := Nat.mul_pos u.pd (Nat.pow_pos u.pi)
  have ps : 0 < E^2*J^42 := Nat.mul_pos (Nat.pow_pos v.pd) (Nat.pow_pos v.pi)
  have a := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos ps))) both
  have b := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos pr))) both
  let K := A*r^2*I
  let L := C^2*t^3*J
  have sk : (x+i)^2=(y+i)*K := by
    simpa only [K,show 2-1=1 from rfl,pow_one] using u.quotient
  have cl : (x+j)^3=(y+j)*L := v.quotient
  have big : 2 ≤ x := by
    by_contra! little
    have p := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have q := p.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 3) 2)
    omega
  have kk : y*K ≤ (2*x)^2 :=
    (Nat.mul_le_mul_right K (by omega : y ≤ y+i)).trans
      (sk.symm.trans_le (Nat.pow_le_pow_left (by omega) _))
  have ll : y*L ≤ (2*x)^3 :=
    (Nat.mul_le_mul_right L (by omega : y ≤ y+j)).trans
      (cl.symm.trans_le (Nat.pow_le_pow_left (by omega) _))
  have idK : (A*I)^85 = K^1*(D*I^42)^2 := by
    rw [mul_pow,show A^85=A*(A^42)^2 by ring,u.split]
    unfold K
    ring
  have idL : (C^2*J)^128 = L^2*(E^2*J^42)^3 := by
    rw [mul_pow,show (C^2)^128=C^4*(C^42)^6 by ring,v.split]
    unfold L
    ring
  obtain ⟨ap,ku,ks⟩ := square_limits hx (hx.trans lt) pr a kk low top split idK
  obtain ⟨cp,lu,ls⟩ := cube_limits hx (hx.trans lt) ps b ll low top split idL
  have aa := (Nat.le_mul_of_pos_right _ u.pi).trans ap
  have cc : C ≤ 3530 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_mul_of_pos_right _ v.pi).trans cp)
  have kl := Tight.low_square hx high.le hi low sk
  have lb := Tight.low_cube hx high.le hj low cl
  let d := (i-j)+(j-i)
  have gap : x+i+d=x+j ∧ y+i+d=y+j ∨ x+j+d=x+i ∧ y+j+d=y+i := by unfold d; omega
  have dd : d=1 ∨ d=2 := by unfold d;omega
  have cop := Tight.apart (by omega) u.ar v.ar u.hit v.hit (by omega : 0 < d) (by omega) (by omega)
  obtain ⟨moda,modc⟩ := Tight.cross ((dvd_mul_right _ _).trans u.hit) u.ay
    ((dvd_mul_right _ _).trans v.hit) v.ay sk cl gap
  obtain ⟨close,lower,upper,_⟩ := Tight.bounds (by omega) (by omega) kl sk cl (by omega : d ≤ 2) gap
  have dr : A^42/D = r := by rw [u.split,Nat.mul_div_cancel _ u.pd]
  have et : C^42/E = t := by rw [v.split,Nat.mul_div_cancel _ v.pd]
  refine ⟨A,C,D,E,I,J,d,K,L,u.wide,aa,v.wide,cc,u.pi,v.pi,u.div,v.div,
    ?_,?_,sk,cl,kl,ku,lb,lu,ks,ls,both,by simpa only [pow_one] using idK,idL,
    dd,cop,moda,modc,close,?_⟩
  · rw [dr]
  · rw [et]
  · have e := Nat.sub_add_cancel upper
    rw [dr,←e,Nat.add_mod,Nat.mod_eq_zero_of_dvd u.hit,Nat.add_zero,Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (by omega)

/-- Any matching pair with reverse powers 43 yields a pair of rows
satisfying precisely the arithmetic filters used in the scan. -/
theorem boxes {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) :
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A ≤ 232 ∧ 2 ≤ C ∧ C ≤ 3530 ∧ 0 < I ∧ 0 < J ∧
      D ∣ A^41 ∧ E ∣ C^41 ∧
      K = A*(A^42/D)^2*I ∧ L = C^2*(C^42/E)^3*J ∧
      (x+i)^2 = (y+i)*K ∧ (x+j)^3 = (y+j)*L ∧
      2^47 ≤ K ∧ K < 2^654 ∧ 2^114 ≤ L ∧ L < 2^1495 ∧
      (K*(D*I^42)^8 < 2^710 ∨ (K < 2^193 ∧ D*I^42 < 2^91)) ∧
      (L*(E^2*J^42)^12 < 2^1603 ∨ (L < 2^414 ∧ E^2*J^42 < 2^137)) ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ (L/K+7) % (A*(A^42/D)) ≤ 14 := by
  obtain ⟨A,C,D,E,I,J,d,K,L,a,aa,c,cc,pi,pj,dv,ev,k,l,sk,cl,kl,ku,ll,lu,ks,ls,_,_,_,rest⟩ :=
    joint_boxes hx lt same hi hj hk ij jk ik sq cube seven back
  exact ⟨A,C,D,E,I,J,d,K,L,a,aa,c,cc,pi,pj,dv,ev,k,l,sk,cl,kl,ku,ll,lu,ks,ls,rest⟩

#print axioms boxes
end ErdosWoods.Three.Benelux.Search43
