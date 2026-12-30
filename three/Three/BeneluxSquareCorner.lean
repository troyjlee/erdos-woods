import Three.BeneluxSquareSieve

/-!
# The smaller center cannot be square in the sparse two-prime family

For t²=x+1 the two numbers (t−1)/2 and (t+1)/2 are consecutive.
One is a power of two and the other a prime above 9. This excludes
3 and 5 from x. Hence 3 divides t, and 5 divides t or x+2.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Shared

private theorem adjacent {A B p : ℕ} (h : 9<A) (odd : ¬2∣A)
    (adj : A+1=B ∨ B+1=A)
    (left : ∀ d : ℕ, d.Prime → d ∣ A → d=p)
    (right : ∀ d : ℕ, d.Prime → d ∣ B → d=2 ∨ d=p) :
    A=p ∧ B=2^B.primeFactorsList.length := by
  obtain ⟨q,hq,qa⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
  have same := left q hq qa
  subst p
  have pure (d : ℕ) (pd : d.Prime) (db : d∣B) : d=2 := by
    rcases right d pd db with yes|rfl
    · exact yes
    exfalso
    apply pd.not_dvd_one
    rcases adj with e|e
    · exact (Nat.dvd_add_iff_right qa).mpr (by rwa [e])
    exact (Nat.dvd_add_iff_right db).mpr (by rwa [e])
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (p:=q) (n:=A)
    (by omega) (fun hp dv => left _ hp dv)
  have ht := odd_power_neighbor (j:=A.primeFactorsList.length) hq
    (fun e => odd (e ▸ qa)) (by rw [←e];omega) pure (by rw [←e];exact adj)
  exact ⟨e.trans ht,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hp dv => pure _ hp dv)⟩

private theorem split_root {x p t : ℕ} (high : 1000≤x) (even : 8∣x)
    (left : ∀ d : ℕ, d.Prime → d ∣ x → d=2 ∨ d=p) (e : x+1=t*t) :
    9<p ∧ 16∣x ∧ 32≤t ∧ ∃ n : ℕ, t+1=2^n ∨ 2^n+1=t := by
  have big : 32≤t := by
    by_contra! h
    linarith only [e,high,Nat.pow_le_pow_left (by omega : t≤31) 2]
  have odd : ¬2∣t := by
    intro h
    have := dvd_mul_of_dvd_left h t
    omega
  obtain ⟨v,rfl⟩ : ∃ v, t=2*v+1 := ⟨t/2,by omega⟩
  have dec : x=4*v*(v+1) := by linarith only [e]
  have dc : ∀ d : ℕ, d.Prime → d ∣ v → d=2 ∨ d=p :=
    fun d hd dv => left d hd (dv.trans ⟨4*(v+1),by rw [dec];ring⟩)
  have dd : ∀ d : ℕ, d.Prime → d ∣ v+1 → d=2 ∨ d=p :=
    fun d hd dv => left d hd (dv.trans ⟨4*v,by rw [dec];ring⟩)
  have four {a : ℕ} (large : 4≤a) (pow : a=2^a.primeFactorsList.length) : 4∣a := by
    have l : 2 ≤ a.primeFactorsList.length := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2)
        (show a.primeFactorsList.length≤1 by omega)
      omega
    exact (Nat.pow_dvd_pow 2 l).trans pow.symm.dvd
  rcases (show ¬2∣v ∨ ¬2∣v+1 by omega) with o|o
  · obtain ⟨ap,bp⟩ := adjacent (A:=v) (B:=v+1) (by omega) o (.inl rfl)
      (fun d hd dv => (dc d hd dv).resolve_left (fun g => o (g ▸ dv))) dd
    refine ⟨by omega,?_,big,⟨(v+1).primeFactorsList.length+1,.inl ?_⟩⟩
    · obtain ⟨a,ha⟩ := four (by omega) bp
      exact ⟨v*a,by rw [dec,mul_assoc,ha];ring⟩
    rw [pow_succ,←bp];omega
  obtain ⟨ap,bp⟩ := adjacent (A:=v+1) (B:=v) (by omega) o (.inr rfl)
    (fun d hd dv => (dd d hd dv).resolve_left (fun g => o (g ▸ dv))) dc
  refine ⟨by omega,?_,big,⟨v.primeFactorsList.length+1,.inr ?_⟩⟩
  · obtain ⟨a,ha⟩ := four (by omega) bp
    exact ⟨a*(v+1),by rw [dec,ha];ring⟩
  rw [pow_succ,←bp];omega

private theorem five_right {x u : ℕ} (sixteen : 16∣x) (three : 3∣x+1)
    (right : ∀ d : ℕ, d.Prime → d ∣ x+2 → d=2 ∨ d=u) (five : 5∣x+2) : False := by
  have f := (right 5 (by decide) five).resolve_left (by decide)
  subst u
  obtain ⟨v,hv⟩ : 2∣x+2 := by omega
  have h : v = 5^v.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dv
    have dx : d∣x+2 := dv.trans ⟨2,by omega⟩
    exact (right _ hd dx).resolve_left (by rintro rfl;omega)
  obtain ⟨a,ha⟩ : ∃ a, v.primeFactorsList.length=2*a ∨ v.primeFactorsList.length=2*a+1 :=
    ⟨v.primeFactorsList.length/2,by omega⟩
  have e : 5^2 ≡ 1 [MOD 24] := by decide
  have d := e.pow a
  rw [one_pow] at d
  rcases ha with ha|ha
  · rw [ha,pow_mul] at h
    rw [←h,Nat.ModEq] at d
    omega
  rw [ha,pow_succ,pow_mul] at h
  have b := d.mul_right 5
  rw [←h,Nat.ModEq] at b
  omega

private theorem five_center {t n : ℕ} (big : 32≤t) (three : 3∣t) (five : 5∣t)
    (spr : ∀ d : ℕ, d.Prime → d ∣ t → d=3 ∨ d=5)
    (pow : t+1=2^n ∨ 2^n+1=t) : False := by
  have f : 2^4 ≡ 1 [MOD 15] := by decide
  have m : 2^n ≡ 2^(n%4) [MOD 15] := by
    have a := (f.pow (n/4)).mul_left (2^(n%4))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at a
    exact a
  rw [Nat.ModEq] at m
  have e : n%4=0 ∧ t+1=2^n := by
    rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h <;>
      rw [h] at m <;> omega
  let z := 2^(n/2)
  have root : t+1=z^2 := by
    rw [e.2]
    dsimp [z]
    rw [←pow_mul,show n/2*2=n by omega]
  have large : 11≤z := by
    have h : 6≤z := by
      by_contra! h
      have := Nat.pow_le_pow_left (show z≤5 by omega) 2
      omega
    by_contra! le
    interval_cases z <;> omega
  have zp : 2∣z := by
    apply dvd_pow_self
    intro h
    simp [z,h] at large
  have both : (z-1)*(z+1)=t := by
    linarith only [root,congrArg (fun a : ℕ => a*(z+1))
      (Nat.sub_add_cancel (show 1≤z by omega))]
  have pure (d : ℕ) (pd : d.Prime) (dv : d ∣ z) : d=2 :=
    (Nat.prime_dvd_prime_iff_eq pd Nat.prime_two).mp (pd.dvd_of_dvd_pow dv)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show z+1≠1 by omega)
  have small := spr p hp (by rw [←both];exact dvd_mul_of_dvd_right pd _)
  have uniq (d : ℕ) (hd : d.Prime) (dd : d∣z-1) : d=8-p := by
    have sm := spr d hd (by rw [←both];exact dvd_mul_of_dvd_left dd _)
    have ne : d≠p := by
      rintro rfl
      have dv : d∣2 := (Nat.dvd_add_iff_right dd).mpr
        (by rwa [show z-1+2=z+1 by omega])
      have := Nat.le_of_dvd (by decide : 0<2) dv
      omega
    omega
  have a := adjacent (A:=z-1) (B:=z) (by omega) (by omega)
    (.inl (by omega)) uniq (fun d hd dd => .inl (pure d hd dd))
  omega

/-- No upper bound on x or y is needed. The contradiction uses
one prime congruent to 3 or 5 modulo eight at the center. -/
theorem sparse_start {x y p q r u : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (s : x+2 ∣ y+2) (eight : 8 ∣ x)
    (left : ∀ d : ℕ, d.Prime → d ∣ x → d=2 ∨ d=p)
    (middle : ∀ d : ℕ, d.Prime → d ∣ x+1 → d=q ∨ d=r)
    (right : ∀ d : ℕ, d.Prime → d ∣ x+2 → d=2 ∨ d=u)
    (hq : q.Prime) (hr : r.Prime) (hu : u.Prime) (ne : u≠2)
    (dq : q ∣ x+1) (good : q%8=3 ∨ q%8=5) : False := by
  obtain ⟨t,ht⟩ := two_prime_center hx lt same l m s eight left middle right
    hq hr hu ne dq good
  obtain ⟨hp,sixteen,big,n,pow⟩ :=
    split_root (dividing_start hx lt same l m s) eight left ht
  have a : ¬3∣x := fun f => by have := left 3 (by decide) f; omega
  have b : ¬5∣x := fun f => by have := left 5 (by decide) f; omega
  have three : 3∣t := by
    have g : t*t%3 = t%3*(t%3)%3 := Nat.mul_mod _ _ _
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> rw [h] at g <;> omega
  have d : 3∣x+1 := ht ▸ dvd_mul_of_dvd_left three _
  have five : 5∣t ∨ 5∣x+2 := by
    have g : t*t%5 = t%5*(t%5)%5 := Nat.mul_mod _ _ _
    rcases (show t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 by omega) with h|h|h|h|h <;>
      rw [h] at g <;> omega
  rcases five with five|five
  · apply five_center big three five _ pow
    intro v hv dv
    have c := middle v hv (ht ▸ dvd_mul_of_dvd_left dv _)
    have t3 := middle 3 (by decide) d
    have t5 := middle 5 (by decide) (ht ▸ dvd_mul_of_dvd_left five _)
    omega
  exact five_right sixteen d right five

#print axioms sparse_start
end ErdosWoods.Three.Benelux.Shared
