import Three.BeneluxRankSplit

/-!
# Projecting a five-term power relation onto the center

Odd and even powers are treated alike. A nontrivial equality forces
positive powers of V and N to coincide after removal of every factor
of 3. If N is prime to 3, this is already a contradiction.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared
namespace Five

private theorem separate {A B D E F : ℕ} (h : (A*B).Coprime (D*E*F))
    (i j k l r : ℕ) : (A^j*B^r).Coprime (D^i*E^k*F^l) := by
  have co : (A^j*B^r).Coprime (D*E*F) :=
    ((h.of_dvd_left (dvd_mul_right _ _)).pow_left j).mul_left
      ((h.of_dvd_left (dvd_mul_left _ _)).pow_left r)
  have de := co.of_dvd_right (dvd_mul_right (D*E) F)
  exact (((de.of_dvd_right (dvd_mul_right _ _)).pow_right i).mul_right
    ((de.of_dvd_right (dvd_mul_left _ _)).pow_right k)).mul_right
      ((co.of_dvd_right (dvd_mul_left _ _)).pow_right l)

private theorem isolate {A B C D : ℕ} (h : A*B=C*D) (ad : A.Coprime D) (cb : C.Coprime B) :
    A=C := by
  apply Nat.dvd_antisymm
  · exact ad.dvd_of_dvd_mul_right (by rw [←h];exact dvd_mul_right _ _)
  exact cb.dvd_of_dvd_mul_right (by rw [h];exact dvd_mul_right _ _)

private theorem normalize (U V W M N i j k l r : ℕ) :
    away (U^i*V^j*W^k*M^l*N^r) =
      (away V^j*away N^r)*(away U^i*away W^k*away M^l) := by
  simp only [away_mul,away_pow]
  ac_rfl

/-- If B has a nontrivial reduced part, a mismatch of B-exponents
forces a positive common power of the two reduced parts. -/
private theorem pair_cancel {A B i j a b : ℕ} (ap : 0<A) (bp : 1<B)
    (h : A^i*B^j=A^a*B^b) (lt : b<j) : ∃ k l : ℕ, 0<k ∧ 0<l ∧ A^k=B^l := by
  have ia : i < a := by
    by_contra! t
    have e := Nat.pow_le_pow_right ap t
    have g := Nat.pow_lt_pow_right bp lt
    exact h.not_gt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left g (Nat.pow_pos ap))
      (Nat.mul_le_mul_right _ e))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ia.le
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  refine ⟨k,l,by omega,by omega,?_⟩
  rw [pow_add,pow_add,←mul_assoc,mul_right_comm (A^i) (A^k) (B^b)] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h.symm

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem project {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    away V ^ j * away N ^ r = away V ^ b * away N ^ e := by
  have sep : (away V*away N).Coprime (away U*away W*away (2*N+3)) :=
    F.separated.of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (away_dvd _) (away_dvd _)) (away_dvd _))
  have red := congrArg away h
  rw [normalize,normalize] at red
  exact isolate red (separate sep a j c d r) (separate sep i b k l e)

theorem nontrivial : 1 < away N := by
  have hn := F.hn
  have nz := away_pos (show 0<N by omega)
  by_contra! le
  have eq : N=3^N.factorization 3 := by
    have t := split N
    rw [show away N=1 by omega, mul_one] at t
    exact t.symm
  have xp : 0 < x := Nat.zero_lt_of_lt F.hx
  have sup (p : ℕ) (hp : p.Prime) (d : p ∣ V) : p ∣ x+1 :=
    Nat.dvd_of_mem_primeFactors ((F.same 1 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+1 by rw [F.mid];exact dvd_mul_of_dvd_right d _) (by omega)))
  have e : 0<N.factorization 3 := by
    by_contra! notpos
    rw [Nat.eq_zero_of_le_zero notpos,pow_zero] at eq
    omega
  have f := F.center
  rw [eq] at f
  have v := centre_power (by omega) Nat.prime_three e f sup
  apply centre_ne (m:=5) (n:=1) xp F.lt F.same (by decide)
  rw [pow_one,F.mid,v,←pow_succ']

/-- Either all five exponents match or there is a positive common power
after removing the factors of 3 from V and N. -/
theorem alternative {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    ∃ m n : ℕ, 0<m ∧ 0<n ∧ away V ^ m=away N ^ n := by
  obtain ⟨_,vp,_⟩ := F.uvw
  have hv := away_pos (show 0<V by omega)
  rcases lt_trichotomy r e with lt|eq|gt
  · exact .inr (pair_cancel hv F.nontrivial (F.project h).symm lt)
  · subst e
    have hi := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.zero_lt_of_lt F.hn)) h
    rw [show 2*N+3=2*(N+1)+1 by ring] at hi
    obtain ⟨q,t,u,v⟩ := quotient_four_independent F.hx F.lt F.same F.left F.mid F.right F.eq hi
    exact .inl ⟨q,t,u,v,rfl⟩
  exact .inr (pair_cancel hv F.nontrivial (F.project h) gt)

theorem need_three {m n : ℕ} (mp : 0<m)
    (pow : away V ^ m=away N ^ n) : 3 ∣ N := by
  by_contra h
  have no : ¬3 ∣ V := fun t => h (F.center_support Nat.prime_three t)
  rw [away_eq no,away_eq h] at pow
  exact even_independent F.hx F.lt F.same F.mid F.hn F.gap (Or.inl mp.ne') pow

theorem independent_of_not_three (h3 : ¬3 ∣ N) {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.alternative h with ok|⟨m,n,mp,_,eq⟩
  · exact ok
  exact (h3 (F.need_three mp eq)).elim

end Frame

end Five

#print axioms Five.Frame.independent_of_not_three
end ErdosWoods.Three.Benelux.Shared
