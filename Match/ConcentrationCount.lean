import Match.ConcentrationRange

/-! # Explicit counts of pairs whose excess is concentrated at one prime -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Benelux.Concentration Real Comparison.Orders
namespace SinglePrime
variable {n m x y p : ℕ}

theorem frame (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (pd : p∣highPart (x+1) (y+1)) :
    ∃ s V : ℕ, Point (x,y) p s V ∧ 2*(y-x)=x*(x+1)*(x+2)*s := by
  obtain ⟨s,lo,gap,d,_⟩ := high_data lt same div
  obtain ⟨V,v⟩ := div 1 (by decide)
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  exact ⟨s,V,⟨pr,by omega,pd.trans (highPart_dvd _ _),v,form,
    (pow_dvd_pow_of_dvd pd _).trans d⟩,gap⟩

theorem choose_point (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) :
    ∃ q s V : ℕ, Point (x,y) q s V ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      value (x,y) p ≤ value (x,y) q := by
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  let E := tenExcess (x+1) (y+1)
  by_cases d : p∣E
  · have dp := Nat.dvd_of_mem_primeFactors (tenExcess_support xp yp (same 1 (by decide)).symm.subset
      (pr.mem_primeFactors d (tenExcess_pos yp).ne'))
    obtain ⟨s,V,f,g⟩ := frame lt same div pr dp
    exact ⟨p,s,V,f,g,le_rfl⟩
  obtain ⟨q,qr,qd,u⟩ := match_ratio_at_least_ten lt same div
  obtain ⟨s,V,f,g⟩ := frame lt same div qr ((highPart_prime_iff xp qr).mpr ⟨qd,u⟩)
  refine ⟨q,s,V,f,g,?_⟩
  change p^(E.factorization p) ≤ q^(E.factorization q)
  rw [Nat.factorization_eq_zero_of_not_dvd d,pow_zero]
  exact Nat.pow_pos qr.pos

theorem count_major {S : Finset (ℕ × ℕ)} (size : 3*n/5≤m)
    (members : ∀ a∈S, let x := a.1; let y := a.2; x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ 2^n≤x+1 ∧ x+1<2^(n+1) ∧
      ∃ p : ℕ, p.Prime ∧ Major n m (log (tenExcess (x+1) (y+1))) (log (value a p))) :
    S.card≤2^(m+123) := by
  refine count_three (n:=n) (r₀:=2*n/5) (r₁:=107*n/250) (by omega) (by omega) size
    (fun a h => (members a h).2.2.2.2.1) ?_
  rintro ⟨x,y⟩ h
  obtain ⟨lt,same,div,lo,hi,p,pr,major⟩ := members (x,y) h
  obtain ⟨q,s,V,A,g,b⟩ := choose_point lt same div pr
  apply zones lt same div lo hi g A
  have vp : 0<value (x,y) p := Nat.pow_pos pr.pos
  have d := log_le_log (show (0:ℝ)<value (x,y) p by exact_mod_cast vp)
    (show (value (x,y) p:ℝ)≤value (x,y) q by exact_mod_cast b)
  rcases major with one|⟨two,three⟩
  · exact Or.inl (by linarith only [one,d])
  exact Or.inr ⟨two,by linarith only [three,d]⟩

end SinglePrime
open SinglePrime

/-- A cofactor at most 2^f outside one prime. In particular take f=0
when the entire excess is a prime power or one. -/
theorem match_concentration_count {S : Finset (ℕ × ℕ)} {n f : ℕ}
    (members : ∀ a∈S, let x := a.1; let y := a.2; let E := tenExcess (x+1) (y+1);
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ 2^n≤x+1 ∧ x+1<2^(n+1) ∧
      ∃ p : ℕ, p.Prime ∧ E≤2^f*p^(E.factorization p)) :
    S.card ≤ 2^(79*n/100+f+123) := by
  apply count_major (n:=n) (by omega)
  rintro ⟨x,y⟩ h
  obtain ⟨lt,same,div,lo,hi,p,pr,cap⟩ := members (x,y) h
  refine ⟨lt,same,div,lo,hi,p,pr,Or.inl ?_⟩
  let E := tenExcess (x+1) (y+1)
  have pp : 0<value (x,y) p := Nat.pow_pos pr.pos
  have ep : 0<E := tenExcess_pos (by omega)
  have a := log_le_log (by positivity : (0:ℝ)<E)
    (show (E:ℝ)≤2^f*value (x,y) p by exact_mod_cast cap)
  rw [log_mul (by positivity) (by positivity),log_pow,←level_def] at a
  have b := level_le (show 79*n ≤ 100*(79*n/100)+99 by omega)
  rw [level_mul,level_add,level_mul] at b
  norm_num only [Nat.cast_ofNat] at b
  rw [level_add]
  have u : level 99=99*log 2 := rfl
  change 79*level n+100*log E≤_
  linarith only [a,b,u]

/-- No bound on the cofactor is needed if a single prime contributes at least
two thirds of the logarithmic excess. -/
theorem match_concentration_share {S : Finset (ℕ × ℕ)} {n : ℕ}
    (members : ∀ a∈S, let x := a.1; let y := a.2; let E := tenExcess (x+1) (y+1);
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ 2^n≤x+1 ∧ x+1<2^(n+1) ∧
      ∃ p : ℕ, p.Prime ∧ E^2≤(p^(E.factorization p))^3) :
    S.card ≤ 2^(99*n/100+123) := by
  apply count_major (n:=n) (by omega)
  rintro ⟨x,y⟩ h
  obtain ⟨lt,same,div,lo,hi,p,pr,cap⟩ := members (x,y) h
  refine ⟨lt,same,div,lo,hi,p,pr,Or.inr ⟨?_,?_⟩⟩
  · have b := level_le (show 99*n ≤ 100*(99*n/100)+99 by omega)
    rw [level_mul,level_add,level_mul] at b
    norm_num only [Nat.cast_ofNat] at b
    exact b
  let E := tenExcess (x+1) (y+1)
  have ep : 0<E := tenExcess_pos (by omega)
  have a := log_le_log (by positivity : (0:ℝ)<(E:ℝ)^2)
    (show (E:ℝ)^2≤(value (x,y) p:ℝ)^3 by exact_mod_cast cap)
  rw [log_pow,log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  exact a

#print axioms match_concentration_count
#print axioms match_concentration_share
end ErdosWoods.Three
