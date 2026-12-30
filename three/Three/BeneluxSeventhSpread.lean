import Three.BeneluxSeventhCenter

/-!
# Unconditional spread of the two center exponents

One of the strict inequalities improves by 1/39 in every orientation.
Clearing the two positive denominators therefore gives a spread greater
than 287/39.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ErdosWoods.Three.Benelux.Shared

theorem center_spread_287 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      287*(x+1).factorization p*(x+1).factorization q +
      39*(x+1).factorization p*(y+1).factorization q <
      39*(y+1).factorization p*(x+1).factorization q := by
  obtain ⟨p,q,hp,hq,ne,dp,dq,a,b,c,d⟩ := center_straddle_113 hx lt same l m r cap
  have ep := hp.factorization_pos_of_dvd (by omega : x+1≠0) dp
  have eq := hq.factorization_pos_of_dvd (by omega : x+1≠0) dq
  refine ⟨p,q,hp,hq,ne,dp,dq,?_⟩
  rcases le_total ((x+1)^5) (y+1) with high|low
  · linarith only [Nat.mul_lt_mul_of_pos_right (c high) eq,Nat.mul_lt_mul_of_pos_left b ep]
  linarith only [Nat.mul_lt_mul_of_pos_right a eq,Nat.mul_lt_mul_of_pos_left (d low) ep]

theorem no_center_pair_113 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) :
    ¬ ((y+1)^13∣(x+1)^113 ∧ (x+1)^17∣(y+1)^13) := by
  rintro ⟨high,low⟩
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  have cap : y+1∣(x+1)^9 := (Nat.pow_dvd_pow_iff (by decide : 13≠0)).mp (by
    rw [←pow_mul]
    exact high.trans (pow_dvd_pow _ (by decide)))
  obtain ⟨a,b⟩ := center_oriented_113 hx lt same l m r cap
  rcases le_total ((x+1)^5) (y+1) with hi|lo
  · obtain ⟨p,_,_,u⟩ := a hi
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 13 py.ne') (pow_ne_zero 113 px.ne')).mpr high p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul] at h
    exact u.not_ge h
  obtain ⟨q,_,_,v⟩ := b lo
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 17 px.ne') (pow_ne_zero 13 py.ne')).mpr low q
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  exact v.not_ge h

/-- In either exceptional strip the common factor of the complementary
quotients contains a fourth power and the center contains a thirteenth power. -/
theorem center_fourth_obstruction {x y V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : y+1=(x+1)*V) (r : x+2∣y+2) (c : (x+1)^9=(y+1)*B)
    (bad : (y+1)^13∣(x+1)^113 ∨ (x+1)^17∣(y+1)^13) :
    ∃ p : ℕ, p.Prime ∧ p^13∣x+1 ∧ p^4∣V.gcd B := by
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  have vp : 0<V := Nat.pos_of_mul_pos_left (m ▸ py)
  have bp : 0<B := Nat.pos_of_mul_pos_left (c ▸ (by positivity : 0<(x+1)^9))
  obtain ⟨p,q,hp,hq,_,_,_,hi,lo⟩ := center_straddle_26 hx lt same l ⟨V,m⟩ r ⟨B,c⟩
  have strip : ∃ i : ℕ, i.Prime ∧
      ((26*(x+1).factorization i < 3*(y+1).factorization i ∧
        13*(y+1).factorization i ≤ 113*(x+1).factorization i) ∨
       (3*(y+1).factorization i < 4*(x+1).factorization i ∧
        17*(x+1).factorization i ≤ 13*(y+1).factorization i)) := by
    rcases bad with h|h
    · have a := (Nat.factorization_le_iff_dvd (pow_ne_zero 13 py.ne') (pow_ne_zero 113 px.ne')).mpr h p
      rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
        smul_eq_mul,smul_eq_mul] at a
      exact ⟨p,hp,.inl ⟨hi,a⟩⟩
    have a := (Nat.factorization_le_iff_dvd (pow_ne_zero 17 px.ne') (pow_ne_zero 13 py.ne')).mpr h q
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul] at a
    exact ⟨q,hq,.inr ⟨lo,a⟩⟩
  obtain ⟨i,pr,w⟩ := strip
  have a := congrArg (fun u : ℕ => u.factorization i) m
  have b := congrArg (fun u : ℕ => u.factorization i) c
  rw [Nat.factorization_mul px.ne' vp.ne',Finsupp.add_apply] at a
  rw [Nat.factorization_pow,Nat.factorization_mul py.ne' bp.ne',Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul] at b
  refine ⟨i,pr,(pr.pow_dvd_iff_le_factorization px.ne').mpr ?_,Nat.dvd_gcd
    ((pr.pow_dvd_iff_le_factorization vp.ne').mpr ?_)
    ((pr.pow_dvd_iff_le_factorization bp.ne').mpr ?_)⟩ <;> omega

#print axioms center_spread_287
#print axioms no_center_pair_113
#print axioms center_fourth_obstruction
end ErdosWoods.Three.Benelux.Shared
