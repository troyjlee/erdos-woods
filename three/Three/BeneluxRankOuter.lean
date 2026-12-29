import Three.BeneluxRankCube

/-!
# The projection onto the endpoint quotients

If three divides the center, neither endpoint quotient can contain
three. A failed five-way relation then forces a positive power of
the reduced endpoint multiplier to be a product of positive powers
of both endpoint quotients.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem compare {p t i a : ℕ} (hp : 1 < p) (cp : p.Coprime t)
    (dv : p^i ∣ p^a * t) : i ≤ a :=
  (Nat.pow_le_pow_iff_right hp).mp
    (Nat.le_of_dvd (Nat.pow_pos (by omega)) ((cp.pow_left i).dvd_of_dvd_mul_right dv))

private theorem positive_power {U W M i k l a c d : ℕ} (hu : 1 < U) (hw : 1 < W)
    (hm : 0<M) (uw : U.Coprime W)
    (su : ∀ p : ℕ, p.Prime → p ∣ U → p ∣ M)
    (sw : ∀ p : ℕ, p.Prime → p ∣ W → p ∣ M)
    (hd : d≤l) (h : U^i*W^k*M^l=U^a*W^c*M^d) :
    (i=a ∧ k=c ∧ l=d) ∨
    ∃ z m n : ℕ, 0<z ∧ 0<m ∧ 0<n ∧ U^m*W^n=M^z := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm d,pow_add,←mul_assoc] at h
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hm) h
  have up : 0<U := by omega
  have wp : 0<W := by omega
  have ia : i≤a := compare hu (uw.pow_right c)
    (by rw [←eq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have kc : k≤c := compare hw (uw.symm.pow_right a)
    (by rw [mul_comm (W^c),←eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ia
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le kc
  have prod : U^m*W^n=M^z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<U^i*W^k)
    rw [eq,pow_add,pow_add];ring
  rcases z.eq_zero_or_pos with hz|hz
  · rw [hz,pow_zero] at prod
    have t := Nat.eq_one_of_dvd_one ((dvd_mul_right _ _).trans prod.dvd)
    have u := Nat.eq_one_of_dvd_one ((dvd_mul_left _ _).trans prod.dvd)
    have := (Nat.pow_right_inj hu).mp (t.trans (pow_zero _).symm)
    have := (Nat.pow_right_inj hw).mp (u.trans (pow_zero _).symm)
    exact .inl (by omega)
  refine .inr ⟨z,m,n,hz,?_,?_,prod⟩
  · by_contra! no
    obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd hu.ne'
    have dv := (su p hp du).trans (dvd_pow_self M hz.ne')
    rw [←prod,Nat.eq_zero_of_le_zero no,pow_zero,one_mul] at dv
    exact hp.not_dvd_one (by rw [←uw.gcd_eq_one];exact Nat.dvd_gcd du (hp.dvd_of_dvd_pow dv))
  by_contra! no
  obtain ⟨p,hp,dw⟩ := Nat.exists_prime_and_dvd hw.ne'
  have dv := (sw p hp dw).trans (dvd_pow_self M hz.ne')
  rw [←prod,Nat.eq_zero_of_le_zero no,pow_zero,mul_one] at dv
  exact hp.not_dvd_one (by rw [←uw.gcd_eq_one];exact Nat.dvd_gcd (hp.dvd_of_dvd_pow dv) dw)

private theorem mismatch {A B i j a b : ℕ} (ap : 0<A) (bp : 1<B)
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

theorem project_ends {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    away U ^ i * away W ^ k * away (2*N+3) ^ l =
    away U ^ a * away W ^ c * away (2*N+3) ^ d := by
  have vp := Nat.zero_lt_of_lt F.uvw.2.1
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos (away_pos vp) (n:=j))
    (Nat.pow_pos (away_pos (Nat.zero_lt_of_lt F.hn)) (n:=r)))
  have hh := congrArg away h
  simp only [away_mul,away_pow] at hh
  calc
    _ = away U^i * away V^j * away W^k * away (2*N+3)^l * away N^r := by ring
    _ = _ := by rw [hh,F.project h];ring

theorem exclude_ends (dx : 3 ∣ x+1) : ¬3 ∣ U ∧ ¬3 ∣ W := by
  constructor
  · intro t
    have d := Nat.dvd_of_mem_primeFactors ((F.same 0 (by decide)).symm.subset
      (Nat.prime_three.mem_primeFactors (show 3 ∣ y+0 by rw [F.left,add_zero];exact dvd_mul_of_dvd_right t _)
        (by have := F.lt;omega)))
    omega
  intro t
  have d := Nat.dvd_of_mem_primeFactors ((F.same 2 (by decide)).symm.subset
    (Nat.prime_three.mem_primeFactors (show 3 ∣ y+2 by rw [F.right];exact dvd_mul_of_dvd_right t _)
      (by omega)))
  omega

theorem outer_alternative (dx : 3 ∣ x+1) {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    ∃ z m n : ℕ, 0<z ∧ 0<m ∧ 0<n ∧ U^m*W^n = away (2*N+3)^z := by
  have eq := F.project_ends h
  obtain ⟨nu,nw⟩ := F.exclude_ends dx
  rw [away_eq nu,away_eq nw] at eq
  obtain ⟨up,vp,wp⟩ := F.uvw
  have cp := (quotient_coprime F.hx F.lt F.same F.left F.mid F.right F.eq).1
  have ds (p : ℕ) (hp : p.Prime) (dv : p ∣ U*W) : p ∣ away (2*N+3) := by
    have dv' : p ∣ away (U*W) := by rw [away_mul,away_eq nu,away_eq nw];exact dv
    exact away_subset (Nat.mul_pos (by omega) (by omega)) hp dv' (fun q hq d => F.outer_support hq d)
  have mp := away_pos (show 0<2*N+3 by omega)
  have su := fun p hp h => ds p hp (dvd_mul_of_dvd_left h W)
  have sw := fun p hp h => ds p hp (dvd_mul_of_dvd_right h U)
  suffices (i=a ∧ k=c ∧ l=d) ∨
      ∃ z m n : ℕ, 0<z ∧ 0<m ∧ 0<n ∧ U^m*W^n = away (2*N+3)^z by
    rcases this with ⟨rfl,rfl,rfl⟩|done
    · left
      have t : V^j*N^r=V^b*N^e := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos
          (Nat.pow_pos (Nat.zero_lt_of_lt up)) (Nat.pow_pos (Nat.zero_lt_of_lt wp)))
          (Nat.pow_pos (show 0<2*N+3 by omega)) : 0<U^i*W^k*(2*N+3)^l)
        convert h using 1 <;> ring
      have eq' : r=e := by
        rcases lt_trichotomy r e with lt|same|gt
        · obtain ⟨m,n,mp,_,pw⟩ := mismatch (Nat.zero_lt_of_lt vp) F.hn t.symm lt
          exact (even_independent F.hx F.lt F.same F.mid F.hn F.gap (Or.inl mp.ne') pw).elim
        · exact same
        obtain ⟨m,n,mp,_,pw⟩ := mismatch (Nat.zero_lt_of_lt vp) F.hn t gt
        exact (even_independent F.hx F.lt F.same F.mid F.hn F.gap (Or.inl mp.ne') pw).elim
      subst e
      exact ⟨rfl,(Nat.pow_right_inj vp).mp
        (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.zero_lt_of_lt F.hn)) t),rfl,rfl,rfl⟩
    exact .inr done
  rcases le_total d l with ge|le
  · exact positive_power up wp mp cp su sw ge eq
  rcases positive_power up wp mp cp su sw le eq.symm with ⟨u,w,t⟩|done
  · exact .inl ⟨u.symm,w.symm,t.symm⟩
  exact .inr done

end Frame
end ErdosWoods.Three.Benelux.Shared.Five
