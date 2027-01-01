import Match.OrbitDouble

/-!
# Packing quotients above a common start

Any common power in two possible center quotients divides the difference
of their multipliers. For at most three center primes, removing the gcd
with the center square leaves at most two primes, and one must carry a
power above half the center. This prime determines the larger start.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three

theorem match_common_divisor {x y z V W d : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (high : 2^80≤x+1)
    (v : y+1=(x+1)*V) (w : z+1=(x+1)*W)
    (dv : d∣V) (dw : d∣W) (big : 2*(x+1)≤7*d) : y=z := by
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨t,lo',gap',_⟩ := high_data lt' same' div'
  have a := PowerSpacing.mixed_height lt same div gap high
  have b := PowerSpacing.mixed_height lt' same' div' gap' high
  have g := Excess.form lt v (by omega) gap
  have h := Excess.form lt' w (by omega) gap'
  have eq : s+V*t=t+W*s := by
    have f : 2*V+s=2+s*(x+1)^2 := by omega
    have k : 2*W+t=2+t*(x+1)^2 := by omega
    linarith only [congrArg (· * t) f, congrArg (· * s) k]
  have av : V*t ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv t)
  have aw : W*s ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dw s)
  have mo : s ≡ t [MOD d] := by
    have u := av.add_left s
    rw [eq] at u
    simpa using u.symm.trans (aw.add_left t)
  rw [←mo.eq_of_lt_of_lt (by omega) (by omega),←gap] at gap'
  omega

private theorem carried {X V s : ℕ} (high : 2^80≤X) (vp : 0<V) (lo : 1155≤s)
    (small : 7*s<2*X) (g : 2*V+(s-2)=s*X^2)
    (supp : V.primeFactors ⊆ X.primeFactors) (few : X.primeFactors.card≤3) :
    ∃ p ∈ X.primeFactors, ∃ j : ℕ, p^j∣V ∧ X<2*p^j := by
  let G := V.gcd (X^2)
  let N := V/G
  let M := X^2/G
  have d : G∣V := Nat.gcd_dvd_left _ _
  have e : G∣X^2 := Nat.gcd_dvd_right _ _
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ vp
  have nd : N∣V := Nat.div_dvd_of_dvd d
  have gn : G*N=V := Nat.mul_div_cancel' d
  have gm : G*M=X^2 := Nat.mul_div_cancel' e
  have co : N.Coprime M := Nat.coprime_div_gcd_div_gcd gp
  have gs : G∣s-2 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
    (by rw [g];exact dvd_mul_of_dvd_right e _)
  have le := Nat.le_of_dvd (by omega : 0<s-2) gs
  have xh : X<X^2 := by nlinarith only [high]
  have mp : 1<M := by
    by_contra! h
    have := Nat.mul_le_mul_left G h
    rw [gm,mul_one] at this
    omega
  have ss : N.primeFactors ⊆ X.primeFactors := (Nat.primeFactors_mono nd vp.ne').trans supp
  have card : N.primeFactors.card≤2 := by
    obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd mp.ne'
    have px := pr.dvd_of_dvd_pow (pd.trans (Nat.div_dvd_of_dvd e))
    have pn : p∉N.primeFactors := fun h =>
      pr.ne_one ((co.of_dvd_left (Nat.dvd_of_mem_primeFactors h)).eq_one_of_dvd pd)
    have h := Finset.card_lt_card (show N.primeFactors ⊂ X.primeFactors from
      ⟨ss,fun k => pn (k (Nat.mem_primeFactors.mpr ⟨pr,px,by omega⟩))⟩)
    omega
  have xl : X^2<2*N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=G)
    have low := Nat.mul_le_mul_right (X^2) (show G+2≤s by omega)
    linarith only [low,g,gn,xh,small,lo,Nat.sub_add_cancel (show 2≤s by omega)]
  by_contra! bad
  have np := Nat.pos_of_dvd_of_pos nd vp
  have bd : N ≤ (X/2)^2 := by
    calc
      N = ∏ p ∈ N.primeFactors, p^N.factorization p :=
        Nat.prod_primeFactors_pow_factorization np.ne'
      _ ≤ (X/2)^N.primeFactors.card := Finset.prod_le_pow_card _ _ _ (by
        intro p hp
        have := bad p (ss hp) _ ((Nat.ordProj_dvd N p).trans nd)
        omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) card
  nlinarith only [xl,bd,Nat.pow_le_pow_left (show 2*(X/2)≤X by omega) 2]


theorem match_carrier {x y V : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1)
    (few : (x+1).primeFactors.card≤3) (v : y+1=(x+1)*V) :
    ∃ p ∈ (x+1).primeFactors, ∃ j : ℕ, p^j∣V ∧ x+1<2*p^j := by
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  refine carried high vp lo (PowerSpacing.mixed_height lt same div gap high)
    (Excess.form lt v (by omega) gap) ?_ few
  rw [same 1 (by decide)]
  exact Nat.primeFactors_mono ⟨x+1,v.trans (mul_comm _ _)⟩ (by omega)

theorem match_three_fiber {x : ℕ} (high : 2^80≤x+1)
    (few : (x+1).primeFactors.card≤3) (S : Finset ℕ)
    (valid : ∀ y∈S, x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i)) : S.card≤(x+1).primeFactors.card := by
  have select (y : ℕ) (hy : y∈S) :
      ∃ p : ℕ, p∈(x+1).primeFactors ∧ ∃ V j : ℕ,
        y+1=(x+1)*V ∧ p^j∣V ∧ x+1<2*p^j := by
    obtain ⟨lt,same,div⟩ := valid y hy
    obtain ⟨V,v⟩ := div 1 (by decide)
    obtain ⟨p,pr,j,d,b⟩ := match_carrier lt same div high few v
    exact ⟨p,pr,V,j,v,d,b⟩
  choose! f hf using select
  refine Finset.card_le_card_of_injOn f (fun y hy => (hf y hy).1) ?_
  intro y hy z hz eq
  obtain ⟨_,V,j,v,d,b⟩ := hf y hy
  obtain ⟨_,W,k,w,e,c⟩ := hf z hz
  obtain ⟨lt,same,div⟩ := valid y hy
  obtain ⟨lt',same',div'⟩ := valid z hz
  rw [←eq] at e c
  rcases le_total j k with h|h
  · exact match_common_divisor lt same div lt' same' div' high v w d
      ((Nat.pow_dvd_pow _ h).trans e) (by omega)
  exact match_common_divisor lt same div lt' same' div' high v w
    ((Nat.pow_dvd_pow _ h).trans d) e (by omega)

#print axioms match_common_divisor
#print axioms match_carrier
#print axioms match_three_fiber
end ErdosWoods.Three
