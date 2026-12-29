import Three.BeneluxRankWitness

/-!
# Two distinct center primes other than three

One occurs in N and V, and the other is absent from both.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Five.Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem split_support {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠3 ∧ q≠3 ∧ p≠q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
      p ∣ N ∧ p ∣ V ∧ ¬q ∣ N ∧ ¬q ∣ V := by
  rcases F.alternative h with ok|⟨m,n,mp,np,pow⟩
  · exact .inl ok
  rcases F.fresh_or_equal h with ok|⟨q,hq,dq,nq⟩
  · exact .inl ok
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd F.nontrivial.ne'
  have dv := hp.dvd_of_dvd_pow ((dvd_pow dp np.ne').trans pow.symm.dvd)
  have d := dv.trans (away_dvd V)
  have dn := dp.trans (away_dvd N)
  have pn : p≠3 := by
    intro t
    exact Nat.prime_three.coprime_iff_not_dvd.mp
      (away_coprime (Nat.zero_lt_of_lt F.hn)).symm (t ▸ dp)
  have dx := Nat.dvd_of_mem_primeFactors ((F.same 1 (by decide)).symm.subset
    (hp.mem_primeFactors (show p ∣ y+1 by rw [F.mid];exact dvd_mul_of_dvd_right d _) (by omega)))
  exact .inr ⟨p,q,hp,hq,pn,fun t => nq (t.symm ▸ F.need_three mp pow),
    fun t => nq (t ▸ dn),dx,dq,dn,d,nq,fun u => nq (F.center_support hq u)⟩

theorem independent_of_single
    (small : ((x+1).primeFactors.erase 3).card ≤ 1)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.split_support h with ok|⟨p,q,hp,hq,p3,q3,ne,dp,dq,_⟩
  · exact ok
  exact (ne (Finset.card_le_one.mp small p
    (Finset.mem_erase.mpr ⟨p3,hp.mem_primeFactors dp (by omega)⟩) q
    (Finset.mem_erase.mpr ⟨q3,hq.mem_primeFactors dq (by omega)⟩))).elim

#print axioms independent_of_single
end ErdosWoods.Three.Benelux.Shared.Five.Frame
