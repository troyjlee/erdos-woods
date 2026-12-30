import Three.BeneluxMassScreen

/-! # Certifying the search over three-prime supports -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen

private theorem represent {n p q : ℕ} (hn : 0<n)
    (support : ∀ d : ℕ, d.Prime → d∣n → d=2 ∨ d=p ∨ d=q) :
    ∃ a j k : ℕ, n=2^a*(p^j*q^k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,0,by simp [one]⟩
    obtain ⟨d,prime,dv⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨b,eq⟩ := dv
    have bp : 0<b := Nat.pos_of_mul_pos_left (eq ▸ hn)
    have bn : b<n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right prime.one_lt bp
    obtain ⟨a,j,k,rep⟩ := ih b bn bp (fun r hpr h => support r hpr
      (h.trans (by rw [eq];exact dvd_mul_left _ _)))
    rcases support d prime ⟨b,eq⟩ with e|e|e
    · exact ⟨a+1,j,k,by rw [eq,rep,e,pow_succ];ring⟩
    · exact ⟨a,j+1,k,by rw [eq,rep,e,pow_succ];ring⟩
    exact ⟨a,j,k+1,by rw [eq,rep,e,pow_succ];ring⟩

private theorem exclusive {U W p j m : ℕ} (cp : U.Coprime W) (hp : 1<p)
    (du : p^j∣U) (dw : p^m∣W) : j=0 ∨ m=0 := by
  by_contra! bad
  have h := Nat.dvd_gcd ((dvd_pow_self p bad.1).trans du) ((dvd_pow_self p bad.2).trans dw)
  rw [cp.gcd_eq_one] at h
  have := Nat.eq_one_of_dvd_one h
  omega

private theorem aligned_pair {p q j k : ℕ} (good : scan p q 67 = true)
    (hp : 3≤p) (hq : 5≤q) (pa : p^j<2^105) (qa : q^k<2^105) :
    (p^j*q^k<2^105 → aligned (p^j*q^k) 1=true ∧ aligned 1 (p^j*q^k)=true) ∧
    aligned (p^j) (q^k)=true ∧ aligned (q^k) (p^j)=true := by
  have jl : j<67 := by
    by_contra! h
    have u := Nat.pow_le_pow_left hp j
    have t := Nat.pow_le_pow_right (show 0<3 by decide) h
    omega
  have kl : k<46 := by
    by_contra! h
    have u := Nat.pow_le_pow_left hq k
    have t := Nat.pow_le_pow_right (show 0<5 by decide) h
    omega
  have r := assignments_at good jl kl
  simp only [assignments,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  rcases r with (a|b)|⟨⟨a,b⟩,c⟩
  · exact (pa.not_ge a).elim
  · exact (qa.not_ge b).elim
  exact ⟨fun z => a.resolve_left z.not_ge,b,c⟩

theorem scan_sound {p q U W : ℕ} (hp : 3≤p) (hq : 5≤q) (good : scan p q 67 = true)
    (wp : 0<W) (lt : W<U) (close : 262144*(U-W)<W) (hi : U<2^105)
    (cp : U.Coprime W)
    (support : ∀ d : ℕ, d.Prime → d∣U*W → d=2 ∨ d=p ∨ d=q) : False := by
  obtain ⟨a,j,k,hu⟩ := represent (wp.trans lt) (fun d hd dv =>
    support d hd (dvd_mul_of_dvd_left dv W))
  obtain ⟨b,m,n,hw⟩ := represent wp (fun d hd dv =>
    support d hd (dvd_mul_of_dvd_right dv U))
  have pd := exclusive cp (by omega : 1<p)
    (show p^j∣U by rw [hu]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (show p^m∣W by rw [hw]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have qd := exclusive cp (by omega : 1<q)
    (show q^k∣U by rw [hu]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    (show q^n∣W by rw [hw]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have pa : 0<p := by omega
  have qa : 0<q := by omega
  have h₁ : p^j*q^k<2^105 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _
    (by positivity : 0<2^a)) (hu ▸ hi)
  have h₂ : p^m*q^n<2^105 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _
    (by positivity : 0<2^b)) (hw ▸ lt.trans hi)
  apply aligned_sound (u:=p^j*q^k) (w:=p^m*q^n) _ (by positivity) (by positivity) a b
    (by rwa [←hu,←hw]) (by rwa [←hu,←hw])
  have pj := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos qa k)) h₁
  have pm := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos qa n)) h₂
  have qk := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos pa j)) h₁
  have qn := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos pa m)) h₂
  rcases pd with rfl|rfl <;> rcases qd with rfl|rfl
  · simpa using ((aligned_pair good hp hq pm qn).1 h₂).2
  · simpa using (aligned_pair good hp hq pm qk).2.2
  · simpa using (aligned_pair good hp hq pj qn).2.1
  simpa using ((aligned_pair good hp hq pj qk).1 h₁).1

#print axioms scan_sound
end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
