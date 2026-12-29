import Three.BeneluxRankLift

/-!
# A fresh center prime in a failed relation

The coprime complement in the extracted square cannot consist entirely
of factors of three. If it did, either the original center positions
would be dependent, or the lifted equation would fail, or the endpoint
progressions would contain no positive factors in range.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem extra_prime {X T : ℕ} (xp : 0<X) (cp : T.Coprime 3) (sq : SquarePart T X)
    (ne : away X ^ 2 ≠ T) :
    ∃ p : ℕ, p.Prime ∧ p ∣ X ∧ ¬p ∣ 3 ∧ ¬p ∣ T := by
  obtain ⟨t,z,ht,hx,cop⟩ := sq
  have nz : 0<z := by rw [hx] at xp;exact Nat.pos_of_mul_pos_left xp
  have nn : away z≠1 := by
    intro one
    have nt : ¬3 ∣ t := fun d => Nat.prime_three.not_dvd_one (by
      rw [←cp.gcd_eq_one];exact Nat.dvd_gcd (by rw [ht];exact dvd_pow d (by decide)) (dvd_refl _))
    apply ne
    rw [hx,ht,away_mul,away_eq nt,one,mul_one]
  obtain ⟨p,hp,pz⟩ := Nat.exists_prime_and_dvd nn
  have dz := pz.trans (away_dvd z)
  refine ⟨p,hp,by rw [hx];exact dvd_mul_of_dvd_right dz t,?_,?_⟩
  · intro bad
    exact hp.not_dvd_one (by rw [←(away_coprime nz).gcd_eq_one];exact Nat.dvd_gcd pz bad)
  intro bad
  rw [ht] at bad
  exact hp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd (hp.dvd_of_dvd_pow bad) dz)

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem independent_of_divides (dx : 3∣x+1) (d : 3*(x+1) ∣ N)
    {i j k l r a b c f e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^f*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=f ∧ r=e := by
  obtain ⟨t,ht⟩ := d
  let H := (x+1)*t
  have nh : N=3*H := by rw [ht,mul_assoc]
  have dh : 3 ∣ H := dvd_mul_of_dvd_left dx _
  rcases F.outer_alternative dx h with ok|⟨z,m,n,zp,mp,np,pw⟩
  · exact ok
  have red : away (2*N+3) = 2*H+1 := by
    rw [show 2*N+3=3*(2*H+1) by omega,away_mul,away_eq (show ¬3 ∣ 2*H+1 by omega)]
    have t : away 3=1 := by rw [away,Nat.prime_three.factorization_self];decide
    rw [t,one_mul]
  rw [red] at pw
  obtain ⟨A,_,ap,_,_,_,ax,_,ra,_⟩ := F.paired dx nh zp mp np pw
  have dh' : x+1 ∣ H := dvd_mul_right _ _
  have lo := Nat.le_of_dvd (by omega : 0<A-1)
    ((Nat.dvd_gcd (dvd_refl (x+1)) (dvd_mul_of_dvd_right dh' 2)).trans ra)
  omega

private theorem at_n {m n : ℕ} (mp : 0<m) (pow : away V^m=away N^n)
    (gt : away N ^ 3 < away V) (sq : SquarePart (away N) (x+1))
    (eq : away (x+1)^2=away N)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  by_cases dx : 3∣x+1
  · by_cases d9 : 9 ∣ N
    · rcases le_or_gt (N.factorization 3) (2*(x+1).factorization 3) with le|lt
      · apply F.independent_of_square_divisor d9 _ h
        conv_rhs => rw [←split (x+1),mul_pow,←pow_mul,mul_comm _ 2,eq]
        exact (split N).symm.dvd.trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ le) (dvd_refl _))
      apply F.independent_of_divides dx _ h
      have dn : away (x+1) ∣ away N := by rw [←eq];exact dvd_pow_self _ (by decide)
      have t := Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show (x+1).factorization 3 + 1 ≤ N.factorization 3 by omega)) dn
      rw [pow_succ',mul_assoc,split,split] at t
      exact t
    obtain ⟨t,_,q,_⟩ := sq
    exact (F.no_small_complement mp pow gt ⟨t,by rw [q,pow_two]⟩ dx d9 eq).elim
  have dv : ¬3 ∣ V := by
    intro bad
    exact dx (Nat.dvd_of_mem_primeFactors ((F.same 1 (by decide)).symm.subset
      (Nat.prime_three.mem_primeFactors (show 3 ∣ y+1 by
        rw [F.mid];exact dvd_mul_of_dvd_right bad _) (by omega))))
  rw [away_eq dx] at eq
  rw [away_eq dv,←eq] at pow
  apply False.elim
  apply centre_ne (m:=m+2*n) (n:=m) (Nat.zero_lt_of_lt F.hx) F.lt F.same (Or.inr mp.ne')
  rw [F.mid,mul_pow,pow,pow_add,pow_mul]

private theorem at_v (jump : Jump (x+1) V N) (eq : away (x+1)^2=away V)
    (le : away V ∣ away N)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  apply F.independent_of_divides jump.1 _ h
  have one : 1≤(x+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega) (k:=1)).mp (by rw [pow_one];exact jump.1)
  have dn : away (x+1) ∣ away N := (dvd_pow_self _ (by decide : 2≠0)).trans (eq.dvd.trans le)
  have t := Nat.mul_dvd_mul (Nat.pow_dvd_pow 3
    (show (x+1).factorization 3 + 1 ≤ N.factorization 3 by rw [jump.2.2.1];omega)) dn
  rw [pow_succ',mul_assoc,split,split] at t
  exact t

/-- Any nontrivial relation forces a prime of X not supplied by N.
This prime also cannot divide V, whose entire support is on N. -/
theorem fresh_or_equal {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ x+1 ∧ ¬p ∣ N := by
  rcases F.alternative h with ok|⟨m,n,mp,np,pow⟩
  · exact .inl ok
  have finish (p : ℕ) (hp : p.Prime) (nt : ¬p ∣ 3) (nd : ¬p ∣ away N) : ¬p ∣ N := by
    intro dv
    rw [←split N] at dv
    exact nd ((hp.dvd_mul.mp dv).resolve_left (fun d => nt (hp.dvd_of_dvd_pow d)))
  rcases (F.reduced_shape mp np pow).2 with ⟨sq,gt,_⟩|⟨jump,sh⟩
  · by_cases eq : away (x+1)^2 = away N
    · exact .inl (F.at_n mp pow gt sq eq h)
    obtain ⟨p,hp,dx,nt,nd⟩ := extra_prime (by omega) (away_coprime (Nat.zero_lt_of_lt F.hn)) sq eq
    exact .inr ⟨p,hp,dx,finish p hp nt nd⟩
  rcases sh with dn|dv|same
  · exact .inl (F.jump_independent_of_divides jump dn.divides h)
  · rcases le_total (away V) (away N) with le|le
    · by_cases eq : away (x+1)^2 = away V
      · exact .inl (F.at_v jump eq (powers_divide F.nontrivial mp pow le) h)
      obtain ⟨p,hp,dx,nt,nd⟩ := extra_prime (by omega)
        (away_coprime (Nat.zero_lt_of_lt F.uvw.2.1)) dv eq
      refine .inr ⟨p,hp,dx,finish p hp nt ?_⟩
      intro bad
      exact nd (hp.dvd_of_dvd_pow ((dvd_pow bad np.ne').trans pow.symm.dvd))
    have dn := powers_divide (F.nontrivial.trans_le le) np pow.symm le
    exact .inl (F.jump_independent_of_divides jump (dn.trans dv.divides) h)
  have dn : away N ∣ (x+1)^2 := by
    apply (Nat.Coprime.of_dvd_left (away_dvd N) (by simp : N.Coprime (N+1))).dvd_of_dvd_mul_left
    rw [←F.center]
    exact dvd_add (by rw [←same];exact away_dvd V) (away_dvd N)
  exact .inl (F.jump_independent_of_divides jump dn h)

theorem independent_of_support (support : (x+1).primeFactors ⊆ N.primeFactors)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.fresh_or_equal h with ok|⟨p,hp,dx,nd⟩
  · exact ok
  exact (nd (Nat.dvd_of_mem_primeFactors (support (hp.mem_primeFactors dx (by omega))))).elim

end Frame
#print axioms Frame.independent_of_support
end ErdosWoods.Three.Benelux.Shared.Five
