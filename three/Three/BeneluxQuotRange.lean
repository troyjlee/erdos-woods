import Three.BeneluxQuotThree
import Three.BeneluxRecipCentre

/-!
# Checking the multiplier up to 1153

The center residue and prime count reduce the interval to a short list.
A failed endpoint square test at a divisor of s·p·q suffices except
for 398, 443, 531, 587, 803, 827, 849, 857, 911, 965, 1019 and 1129.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private def endpointFails (s p d q : ℕ) : Bool :=
  [3,7,5,8,11,13,17,97,113,677].any fun m =>
    decide (m ∣ s*p*q) &&
      (List.range m).all fun z => decide ((2*d*z^2)%m ≠ 2%m)

private def checkQ (s p d q : ℕ) : Bool :=
  if 1<q ∧ q ∣ s+1 ∧ ¬p ∣ q ∧ q.gcd d=1 then endpointFails s p d q else true

private def checkD (s p d : ℕ) : Bool :=
  if 1<d ∧ d ∣ s+1 ∧ ¬p ∣ d ∧ ¬4 ∣ d ∧ ¬9 ∣ d ∧ ¬25 ∣ d ∧ ¬49 ∣ d then
    (List.range (s+2)).all (checkQ s p d)
  else true

private def centreOK (p e A : ℕ) : Bool :=
  if p=2 then decide (3 ≤ e ∧ A%16 = 2) else
  decide (¬p ∣ A) && (List.range p).any fun z => decide (A%p=(2*z^2)%p)

private def checkE (s p e : ℕ) : Bool :=
  if 0<e ∧ p^(2*e) ∣ s-2 then
    if centreOK p e ((s-2)/p^(2*e)) then
      if 3 ≤ (s+1).primeFactors.card then
        (List.range (s+1)).all (checkD s p)
      else true
    else true
  else true

private def checkS (s : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].all fun p => (List.range 6).all (checkE s p)

private def skipped (s : ℕ) : Prop :=
  s=398 ∨ s=443 ∨ s=531 ∨ s=587 ∨ s=803 ∨ s=827 ∨ s=849 ∨ s=857 ∨ s=911 ∨ s=965 ∨ s=1019 ∨ s=1129
private instance (s : ℕ) : Decidable (skipped s) := by unfold skipped; infer_instance

private theorem checked : (List.range 936).all
    (fun i => if skipped (218+i) then true else checkS (218+i)) = true := by
  decide +kernel

private theorem contradict_endpoint {s X p d q z : ℕ} (px : p ∣ X)
    (mod : 2*d*z^2 ≡ 2 [MOD s*X*q]) (hit : endpointFails s p d q = true) : False := by
  obtain ⟨m,mem,test⟩ := List.any_eq_true.mp hit
  rw [Bool.and_eq_true] at test
  obtain ⟨dv,reject⟩ := test
  have pos : 0<m := by simp at mem;omega
  have md := (of_decide_eq_true dv).trans (mul_dvd_mul (mul_dvd_mul (dvd_refl s) px) (dvd_refl q))
  have red := mod.of_dvd md
  have no := of_decide_eq_true (List.all_eq_true.mp reject (z%m)
    (List.mem_range.mpr (Nat.mod_lt _ pos)))
  apply no
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact red

private theorem use_endpoint {s X p : ℕ} (hp : p.Prime) (px : p ∣ X)
    (res : ∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ X ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*X*q])
    (test : (List.range (s+1)).all (checkD s p) = true) : False := by
  obtain ⟨d,z,q,lo,hi,sq,dd,cop,hq,dq,nx,nd,mod⟩ := res
  have pd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left px)
  have pq : ¬p ∣ q := fun t => nx (((Nat.prime_dvd_prime_iff_eq hp hq).mp t) ▸ px)
  have four : ¬4 ∣ d := fun dv => (by decide : ¬IsUnit (2:ℕ)) (sq 2 dv)
  have nine : ¬9 ∣ d := fun dv => (by decide : ¬IsUnit (3:ℕ)) (sq 3 dv)
  have twentyFive : ¬25 ∣ d := fun dv => (by decide : ¬IsUnit (5:ℕ)) (sq 5 dv)
  have fortyNine : ¬49 ∣ d := fun dv => (by decide : ¬IsUnit (7:ℕ)) (sq 7 dv)
  have td := List.all_eq_true.mp test d (List.mem_range.mpr hi)
  rw [checkD,ite_eq_left ⟨lo,dd,pd,four,nine,twentyFive,fortyNine⟩] at td
  have qs := Nat.le_of_dvd (Nat.succ_pos _) dq
  have tq := List.all_eq_true.mp td q (List.mem_range.mpr (by omega))
  rw [checkQ,ite_eq_left ⟨hq.one_lt,dq,pq,hq.coprime_iff_not_dvd.mpr nd⟩] at tq
  exact contradict_endpoint px mod tq

private theorem use_centre {s p e T A : ℕ} (hp : p.Prime) (he : 0<e)
    (sa : s=2+p^(2*e)*A) (res : A ≡ 2*T^2 [MOD p^(2*e)])
    (odd : p ≠ 2 → ¬p ∣ A) (two : p=2 → 3 ≤ e ∧ A%16=2)
    (lo : 218 ≤ s) (hi : s < 1154) (other : ¬skipped s)
    (three : 3 ≤ (s+1).primeFactors.card) :
    (List.range (s+1)).all (checkD s p) = true := by
  have split : s-2=p^(2*e)*A := by omega
  have dv : p^(2*e) ∣ s-2 := ⟨A,split⟩
  have size := Nat.le_of_dvd (by omega : 0<s-2) dv
  have cap : p<34 := by
    by_contra! big
    have h := (Nat.pow_le_pow_left big 2).trans
      (Nat.pow_le_pow_right hp.pos (by omega : 2≤2*e))
    omega
  have bound : e<6 := by
    by_contra! big
    have h := (Nat.pow_le_pow_left hp.two_le 12).trans
      (Nat.pow_le_pow_right hp.pos (by omega : 12≤2*e))
    omega
  have primes : p ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) := by
    clear * - cap hp
    revert hp
    interval_cases p <;> decide
  have ok : centreOK p e A = true := by
    unfold centreOK
    split
    · next eq => exact decide_eq_true (two eq)
    next ne =>
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (odd ne),List.any_eq_true.mpr ⟨T%p,List.mem_range.mpr
        (Nat.mod_lt _ hp.pos),decide_eq_true ?_⟩⟩
      have sub : T%p ≡ T [MOD p] := Nat.mod_mod _ _
      exact (res.of_dvd (dvd_pow_self p (by omega))).trans ((sub.pow 2).mul_left 2).symm
  have test := List.all_eq_true.mp checked (s-218) (List.mem_range.mpr (by omega))
  change (if skipped (218+(s-218)) then true else checkS (218+(s-218))) = true at test
  rw [show 218+(s-218)=s by omega,ite_eq_right other] at test
  have tp := List.all_eq_true.mp test p primes
  have te := List.all_eq_true.mp tp e (List.mem_range.mpr bound)
  change checkE s p e = true at te
  have quotient : (s-2)/p^(2*e) = A := by
    rw [split,Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  rw [checkE,ite_eq_left ⟨he,dv⟩,quotient,ite_eq_left ok,ite_eq_left three] at te
  exact te

/-- The center cofactor, prime count and endpoint residue leave twelve
possible multipliers below 1154. -/
theorem dividing_gap_1154_cases {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, (s=398 ∨ s=443 ∨ s=531 ∨ s=587 ∨ s=803 ∨ s=827 ∨
      s=849 ∨ s=857 ∨ s=911 ∨ s=965 ∨ s=1019 ∨ s=1129 ∨ 1154 ≤ s) ∧
      2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap hx lt same l m r
  refine ⟨s,?_,eq⟩
  by_contra! no
  obtain ⟨p,e,T,A,hp,he,hx',_,sa,_,res,odd,two⟩ := centre_residue hx lt same l m r eq
  have px : p ∣ x+1 := by rw [hx']; exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
  exact use_endpoint hp px (endpoint_residue_prime hx lt same l r eq)
    (use_centre hp he sa res odd two low (by omega) (by unfold skipped;omega) (multiplier_three hx lt same l r eq))

/-- The center cofactor, prime count and endpoint residue leave eleven
possible multipliers below 1129. -/
theorem dividing_gap_1129_cases {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, (s=398 ∨ s=443 ∨ s=531 ∨ s=587 ∨ s=803 ∨ s=827 ∨
      s=849 ∨ s=857 ∨ s=911 ∨ s=965 ∨ s=1019 ∨ 1129 ≤ s) ∧
      2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap_1154_cases hx lt same l m r
  exact ⟨s,by omega,eq⟩

/-- The six initial exceptions lie below 849. -/
theorem dividing_gap_849_cases {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, (s=398 ∨ s=443 ∨ s=531 ∨ s=587 ∨ s=803 ∨ s=827 ∨ 849 ≤ s) ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap_1129_cases hx lt same l m r
  exact ⟨s,by omega,eq⟩

/-- Below 531 only the first two exceptions are relevant. -/
theorem dividing_gap_531_cases {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, (s=398 ∨ s=443 ∨ 531 ≤ s) ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap_849_cases hx lt same l m r
  exact ⟨s,by omega,eq⟩

/-- Both exceptions are at least 398. -/
theorem dividing_gap_398 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 398 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap_531_cases hx lt same l m r
  exact ⟨s,by omega,eq⟩

#print axioms dividing_gap_1129_cases
#print axioms dividing_gap_849_cases
#print axioms dividing_gap_531_cases
#print axioms dividing_gap_398
end ErdosWoods.Three.Benelux.Shared
