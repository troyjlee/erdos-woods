import Three.BeneluxRankOuter

/-!
# Two simultaneous periods on the endpoint multiplier

Set H = N/3 and T = gcd(X,2H) when 9 divides N. On a putative
endpoint relation, split 2H+1 into A and B according to the two
endpoint supports. Both split factors have coprime orders dividing
the exponents of U and W, respectively. Since AB ≡ 1 modulo T,
both factors must be 1 modulo T.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem simultaneous {A B T i j : ℕ} (ap : 1<A)
    (cp : i.Coprime j) (inv : A*B ≡ 1 [MOD T])
    (a : A^i ≡ 1 [MOD T]) (b : B^j ≡ 1 [MOD T]) : T ∣ A-1 := by
  have t := inv.pow j
  rw [mul_pow,one_pow] at t
  have g := b.mul_left (A^j)
  rw [mul_one] at g
  have pos := Nat.zero_lt_of_lt ap
  have d := Nat.dvd_gcd
    ((Nat.modEq_iff_dvd' (Nat.pow_pos pos)).mp a.symm)
    ((Nat.modEq_iff_dvd' (Nat.pow_pos pos)).mp (t.symm.trans g))
  rwa [Nat.pow_sub_one_gcd_pow_sub_one,cp.gcd_eq_one,pow_one] at d

private theorem distinct_large {A B T : ℕ} (ap : 1<A) (bp : 1<B)
    (cop : A.Coprime B) (a : T ∣ A-1) (b : T ∣ B-1) :
    (T+1)*(2*T+1) ≤ A*B := by
  have ne : A≠B := by intro h;subst B;exact ap.ne' (cop.eq_one_of_dvd (dvd_refl _))
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  have one : 1≤k := by by_contra! h; rw [show k=0 by omega,mul_zero] at hk;omega
  have two : 1≤l := by by_contra! h; rw [show l=0 by omega,mul_zero] at hl;omega
  have i := Nat.mul_le_mul_left T one
  have j := Nat.mul_le_mul_left T two
  rcases (by
    by_contra! low;rw [show k=1 by omega] at hk;rw [show l=1 by omega] at hl;omega :
      2≤k ∨ 2≤l) with h|h
  · have := Nat.mul_le_mul_left T h
    rw [mul_comm A]
    exact Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left T h
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem component_input {A y x t : ℕ} (yp : 0 < y)
    (same : y.primeFactors ⊆ x.primeFactors) (dy : A ∣ y)
    (d : A ∣ x*t) (nt : ¬3 ∣ A) (dist : t=x+3 ∨ x=t+3) : A ∣ x := by
  have cop : A.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp dp dt
    have dx := Nat.dvd_of_mem_primeFactors (same (hp.mem_primeFactors (dp.trans dy) yp.ne'))
    have dv : p ∣ 3 := by
      rcases dist with h|h
      · exact (Nat.dvd_add_iff_right dx).mpr (h ▸ dt)
      exact (Nat.dvd_add_iff_right dt).mpr (h ▸ dx)
    have e : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp dv).resolve_left hp.ne_one
    exact nt (e ▸ dp)
  exact cop.dvd_of_dvd_mul_right d

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

/-- A necessary factorization with both factors in the same progression. -/
theorem paired_full {H z m n : ℕ} (dx : 3 ∣ x+1) (nh : N=3*H)
    (zp : 0<z) (mp : 0<m) (np : 0<n) (pw : U^m*W^n=(2*H+1)^z) :
    ∃ A B : ℕ, 1<A ∧ 1<B ∧ A*B=2*H+1 ∧ A.Coprime B ∧ A ≤ x ∧ B ≤ x+2 ∧
      (x+1).gcd (2*H) ∣ A-1 ∧ (x+1).gcd (2*H) ∣ B-1 ∧
      A ∣ x ∧ B ∣ x+2 ∧ U^m=A^z ∧ W^n=B^z := by
  have hx := F.hx
  have lt := F.lt
  obtain ⟨up,_,wp⟩ := F.uvw
  have cp := (quotient_coprime F.hx F.lt F.same F.left F.mid F.right F.eq).1
  have co := (cp.pow_left m).pow_right n
  obtain ⟨A,a⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) pw
  obtain ⟨B,b⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((mul_comm (W^n) (U^m)).trans pw)
  have ab : A*B=2*H+1 := (Nat.pow_left_inj zp.ne').mp (by rw [mul_pow,←a,←b,pw])
  have da : A ∣ 2*H+1 := by rw [←ab];exact dvd_mul_right _ _
  have db : B ∣ 2*H+1 := by rw [←ab];exact dvd_mul_left _ _
  have base : 2*(N+1)+1 = 3*(2*H+1) := by omega
  have f : 2*U = 2*(2*(N+1)+1) + x*(x+3)*(2*(N+1)) := by linarith only [F.ends.1]
  have g : 2*W = 2*(2*(N+1)+1) + (x+2)*(x-1)*(2*(N+1)) := by
    have tt := congrArg (fun a => (x+2)*a*(2*(N+1))) (Nat.sub_add_cancel (by omega : 1≤x))
    linarith only [tt,F.ends.2]
  have au : A≤U := (Nat.le_of_dvd (by omega) da).trans (by omega)
  have bw : B≤W := (Nat.le_of_dvd (by omega) db).trans (by omega)
  have modU : U ≡ 1 [MOD x+1] := by rw [F.ends.1,mul_assoc,mul_left_comm];simp [Nat.ModEq]
  have modW : W ≡ 1 [MOD x+1] := by rw [F.ends.2,mul_assoc,mul_left_comm];simp [Nat.ModEq]
  obtain ⟨ap,ua,p,i,_,pu,pa⟩ := powered_factor up mp a au modU
  obtain ⟨bp,wb,q,j,_,qw,pb⟩ := powered_factor wp np b bw modW
  have ad := component_dvd (by rw [base];exact dvd_mul_of_dvd_right da _) ua f
  have bd := component_dvd (by rw [base];exact dvd_mul_of_dvd_right db _) wb g
  obtain ⟨nu,nw⟩ := F.exclude_ends dx
  have adx := component_input (by omega : 0<y)
    (F.same 0 (by decide)).symm.subset (by rw [F.left];exact dvd_mul_of_dvd_right ua _) ad
    (fun e => nu (e.trans ua)) (by omega)
  have bdx := component_input (by omega : 0<y+2)
    (F.same 2 (by decide)).symm.subset (by rw [F.right];exact dvd_mul_of_dvd_right wb _) bd
    (fun e => nw (e.trans wb)) (by omega)
  have ax := Nat.le_of_dvd (by omega) adx
  have bx := Nat.le_of_dvd (by omega) bdx
  have small : N+1 ≤ 2*(x+1)^2 := by nlinarith only [nh,ab,Nat.mul_le_mul ax bx]
  have cop := F.coprime_ends small pu qw
  let T := (x+1).gcd (2*H)
  have modab : A*B ≡ 1 [MOD T] := by
    rw [ab]
    exact ((Nat.modEq_iff_dvd' (by omega : 1≤2*H+1)).mpr (by simpa using Nat.gcd_dvd_right (x+1) (2*H))).symm
  have ra := pa.of_dvd (Nat.gcd_dvd_left (x+1) (2*H))
  have rb := pb.of_dvd (Nat.gcd_dvd_left (x+1) (2*H))
  exact ⟨A,B,ap,bp,ab,Nat.Coprime.of_dvd ua wb cp,ax,bx,
    simultaneous ap cop modab ra rb,
    simultaneous bp cop.symm (by rwa [mul_comm B A]) rb ra,adx,bdx,a,b⟩

theorem paired {H z m n : ℕ} (dx : 3 ∣ x+1) (nh : N=3*H)
    (zp : 0<z) (mp : 0<m) (np : 0<n) (pw : U^m*W^n=(2*H+1)^z) :
    ∃ A B : ℕ, 1<A ∧ 1<B ∧ A*B=2*H+1 ∧ A.Coprime B ∧ A ≤ x ∧ B ≤ x+2 ∧
      (x+1).gcd (2*H) ∣ A-1 ∧ (x+1).gcd (2*H) ∣ B-1 := by
  obtain ⟨A,B,ap,bp,ab,cp,ax,bx,ra,rb,_⟩ := F.paired_full dx nh zp mp np pw
  exact ⟨A,B,ap,bp,ab,cp,ax,bx,ra,rb⟩

/-- If the part of N left after removing one factor 3 divides X²,
the necessary progression is too sparse to supply two factors. -/
theorem independent_of_large_gcd {H : ℕ} (dx : 3 ∣ x+1)
    (nh : N=3*H) (dh : 3 ∣ H) (ge : H ≤ (x+1).gcd (2*H) ^ 2)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.outer_alternative dx h with ok|⟨z,m,n,zp,mp,np,pw⟩
  · exact ok
  have red : away (2*N+3) = 2*H+1 := by
    rw [show 2*N+3=3*(2*H+1) by omega,away_mul,away_eq (show ¬3 ∣ 2*H+1 by omega)]
    have t : away 3=1 := by rw [away,Nat.prime_three.factorization_self];decide
    rw [t,one_mul]
  rw [red] at pw
  obtain ⟨A,B,ap,bp,ab,co,_,_,ra,rb⟩ := F.paired dx nh zp mp np pw
  have t := distinct_large ap bp co ra rb
  have pos := Nat.gcd_pos_of_pos_left (2*H) (by omega : 0<x+1)
  nlinarith only [ab,ge,t,pos]

theorem independent_of_square_divisor (d9 : 9 ∣ N) (dn : N ∣ (x+1)^2)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  obtain ⟨H,nh⟩ := (show 3 ∣ N by omega)
  have dx := Nat.prime_three.dvd_of_dvd_pow ((show 3 ∣ N by omega).trans dn)
  refine F.independent_of_large_gcd dx nh (by omega) ?_ h
  apply Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  rw [←Nat.pow_gcd_pow]
  have dh := dvd_mul_left H 2
  exact Nat.dvd_gcd ((nh ▸ dvd_mul_left H 3 : H ∣ N).trans dn)
    (dh.trans (dvd_pow_self _ (by decide : 2≠0)))

end Frame

#print axioms Frame.independent_of_large_gcd
#print axioms Frame.independent_of_square_divisor
end ErdosWoods.Three.Benelux.Shared.Five
