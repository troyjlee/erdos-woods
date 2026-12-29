import Three.BeneluxRankPeriod
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Five-way independence at odd center parameters

For odd N with 9 ∣ N, the factor 2N/3+1 is 3 modulo 4 and 1 modulo 3.
An endpoint relation would force one endpoint quotient to be a square,
so V cannot be a square. The same relation gives V ≡ 1 mod (2N/3+1),
excluding three times a square by quadratic reciprocity.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem not_three_square {T z : ℕ} (a : T%4=3) (b : T%3=1)
    (h : 3*z^2 ≡ 1 [MOD T]) : False := by
  have r := jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) (show T%2=1 by omega)
  have j := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (show T ≡ 1 [MOD 3] from b))
  rw [Nat.cast_one,jacobiSym.one_left] at j
  rw [ite_eq_left ⟨by decide,a⟩,j] at r
  have t := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)
  rw [Nat.cast_one,jacobiSym.one_left,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,
    jacobiSym.pow_left,←r] at t
  nlinarith only [t,sq_nonneg (jacobiSym (z:ℤ) T)]

private theorem square_if_neg {A U n m : ℕ} (up : 1<U) (mp : 0<m)
    (pow : U^m=A^n) (le : A≤U) (um : U ≡ 1 [MOD 4]) (am : A%4=3) :
    ∃ p : ℕ, U=p^2 := by
  obtain ⟨_,_,p,k,_,pu,ak⟩ := powered_factor up mp pow le um
  rcases Nat.even_or_odd k with ⟨t,kt⟩|⟨t,kt⟩
  · exact ⟨p^t,by rw [pu,kt,pow_add,pow_two]⟩
  have two : A^2 ≡ 1 [MOD 4] := by rw [Nat.ModEq,Nat.pow_mod,am]
  rw [kt,pow_succ,pow_mul] at ak
  have r := (two.pow t).mul_right A
  rw [one_pow,one_mul] at r
  have t := r.symm.trans ak
  rw [Nat.ModEq,am] at t
  contradiction

private theorem residue_factor {A B : ℕ} (ab : A*B%4=3) : A%4=3 ∨ B%4=3 := by
  rw [Nat.mul_mod] at ab
  by_contra! h
  rcases (by omega : A%4=0 ∨ A%4=1 ∨ A%4=2) with a|a|a <;> rw [a] at ab <;> omega

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem odd_restriction {H z m n : ℕ} (dx : 3 ∣ x+1) (nh : N=3*H)
    (dh : 3 ∣ H) (odd : Odd N)
    (zp : 0<z) (mp : 0<m) (np : 0<n) (pw : U^m*W^n=(2*H+1)^z) :
    ¬ IsSquare (away V) := by
  obtain ⟨A,B,_,_,ab,_,ax,bx,_,_,da,db,pa,pb⟩ := F.paired_full dx nh zp mp np pw
  obtain ⟨up,_,wp⟩ := F.uvw
  have hx := F.hx
  obtain ⟨r,hr⟩ := odd
  have neg : (2*H+1)%4=3 := by omega
  have du : U ≡ 1 [MOD 4] := by
    apply Nat.ModEq.of_dvd (show 4 ∣ 2*(N+1) by omega)
    apply period_even (m:=x+1)
    linarith only [F.ends.1]
  have dw : W ≡ 1 [MOD 4] := by
    apply Nat.ModEq.of_dvd (show 4 ∣ 2*(N+1) by omega)
    apply period_even (m:=x)
    linarith only [F.ends.2]
  have ua : A≤U := by nlinarith only [ax,F.ends.1,Nat.mul_le_mul_right (x+1) (by omega : 1≤N+1),
    Nat.le_mul_of_pos_right ((N+1)*(x+1)) (by omega : 0<x+1+1)]
  have wb : B≤W := by nlinarith only [bx,F.ends.2,Nat.mul_le_mul_right (x+1) (by omega : 1≤N+1),
    Nat.le_mul_of_pos_right ((N+1)*(x+1)) (by omega : 0<x)]
  rintro ⟨t,ht⟩
  have v := split V
  rw [ht] at v
  rcases Nat.even_or_odd (V.factorization 3) with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,pow_add] at v
    have sq : V=(3^k*t)^2 := by rw [←v];ring
    rcases residue_factor (by rw [ab];exact neg : A*B%4=3) with na|nb
    · obtain ⟨p,pu⟩ := square_if_neg up mp pa ua du na
      have bad := Overlap.positions (by omega) F.lt F.same (i:=0) (j:=1) (by decide) (by decide)
      change ¬IsSquare (x*y*((x+1)*(y+1))) at bad
      exact bad ⟨x*p*((x+1)*(3^k*t)),by rw [F.mid,F.left,pu,sq];ring⟩
    obtain ⟨p,qw⟩ := square_if_neg wp np pb wb dw nb
    have bad := Overlap.positions (by omega) F.lt F.same (i:=1) (j:=2) (by decide) (by decide)
    exact bad ⟨(x+1)*(3^k*t)*((x+2)*p),by rw [F.mid,F.right,qw,sq];ring⟩
  rw [hk,pow_succ,mul_comm 2 k,pow_mul] at v
  have sq : V=3*(3^k*t)^2 := by rw [←v];ring
  have d : 2*H+1 ∣ x*(x+2) := ab ▸ Nat.mul_dvd_mul da db
  have vc : V ≡ 1 [MOD 2*H+1] := by
    have e : V=(N+1)*(x*(x+2))+1 := by linarith only [F.center]
    rw [e]
    exact ((Nat.modEq_iff_dvd' (by omega : 1≤(N+1)*(x*(x+2))+1)).mpr
      (by simpa using dvd_mul_of_dvd_right d (N+1))).symm
  rw [sq] at vc
  exact not_three_square neg (by omega) vc

theorem jump_divides (hi : Jump (x+1) V N) : 9 ∣ N := by
  have np := Nat.zero_lt_of_lt F.hn
  have one : 1 ≤ (x+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by rw [pow_one];exact hi.1)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization np.ne' (k:=2)).mpr
    (by rw [hi.2.2.1];omega)

theorem jump_independent_of_divides (jump : Jump (x+1) V N) (dn' : away N ∣ (x+1)^2)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  have d3 : 3^N.factorization 3 ∣ (x+1)^2 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr
      (by rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,jump.2.2.1])
  have full := ((away_coprime (Nat.zero_lt_of_lt F.hn)).symm.pow_left _).mul_dvd_of_dvd_of_dvd d3 dn'
  rw [split] at full
  exact F.independent_of_square_divisor (F.jump_divides jump) full h

/-- If an odd N allows dependence then its factor prime to three
is the square of a coprime component of the center X. In particular
N is a square or three times a square. -/
theorem odd_alternative (odd : Odd N) {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    (3 ∣ N ∧ SquarePart (away N) (x+1) ∧ away N ^ 3 < away V ∧ away N ^ 3 ∣ away V) := by
  rcases F.alternative h with ok|⟨m,n,mp,np,pow⟩
  · exact .inl ok
  rcases F.reduced_shape mp np pow with ⟨d,shape|⟨jump,sh⟩⟩
  · exact .inr ⟨d,shape⟩
  have d9 := F.jump_divides jump
  obtain ⟨H,nh⟩ := (show 3 ∣ N by omega)
  have dh : 3 ∣ H := by omega
  rcases F.outer_alternative jump.1 h with ok|⟨z,w,t,zp,wp,tp,pw⟩
  · exact .inl ok
  have red : away (2*N+3) = 2*H+1 := by
    rw [show 2*N+3=3*(2*H+1) by omega,away_mul,away_eq (show ¬3 ∣ 2*H+1 by omega)]
    have t : away 3=1 := by rw [away,Nat.prime_three.factorization_self];decide
    rw [t,one_mul]
  rw [red] at pw
  have bad := F.odd_restriction jump.1 nh dh odd zp wp tp pw
  rcases sh with dn|⟨q,_,sq,_⟩|eq
  · exact .inl (F.jump_independent_of_divides jump dn.divides h)
  · exact (bad ⟨q,by rw [sq,pow_two]⟩).elim
  have dn' : away N ∣ (x+1)^2 := by
    apply (Nat.Coprime.of_dvd_left (away_dvd N) (by simp : N.Coprime (N+1))).dvd_of_dvd_mul_left
    rw [←F.center]
    exact dvd_add (by rw [←eq];exact away_dvd V) (away_dvd N)
  exact .inl (F.jump_independent_of_divides jump dn' h)

theorem independent_of_odd (odd : Odd N) (ns : ¬ IsSquare (away N))
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.odd_alternative odd h with ok|⟨_,⟨t,_,ht,_⟩,_⟩
  · exact ok
  exact (ns ⟨t,by rw [ht,pow_two]⟩).elim

end Frame
#print axioms Frame.independent_of_odd
end ErdosWoods.Three.Benelux.Shared.Five
