import Three.BeneluxRecipPower

/-!
# Denominators in Pell equations of small square norm

Multiplication by m − √(m²+1) interchanges the norms d² and −d².
When d² < 2m − 1, the denominator decreases until we reach an
obvious multiple of d. Thus for a square center quotient and multiplier
2(1+m²), divisibility of the smaller center by a large enough factor
of m already forces the dependent solution.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem step {m w T d : ℕ} (big : d^2+2 ≤ 2*m) (tp : 0 < T)
    (eq : w^2+d^2=(m^2+1)*T^2 ∨ w^2=(m^2+1)*T^2+d^2) :
    m*T ≤ w ∧ w < m*T+T := by
  have high : d^2+2 ≤ 2*m*T^2 :=
    big.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos tp))
  constructor
  · by_contra! bad
    have e : m*T-1+1=m*T := by omega
    have low := Nat.pow_le_pow_left (show w ≤ m*T-1 by omega) 2
    have lt : d^2+2 ≤ 2*(m*T) := by
      rw [←mul_assoc]
      exact big.trans (Nat.le_mul_of_pos_right _ tp)
    have z : w^2+2*(m*T) ≤ (m*T)^2+1 := by rw [←e]; nlinarith only [low]
    rcases eq with eq | eq <;> nlinarith only [lt,z,eq,Nat.zero_le (T^2),Nat.zero_le (d^2)]
  · by_contra! bad
    have h := Nat.pow_le_pow_left bad 2
    rcases eq with eq | eq <;> nlinarith only [eq,h,high,Nat.zero_le (d^2)]

/-- Both coordinates are divisible by d, uniformly in the choice of sign. -/
theorem pell_small {m w T d : ℕ} (big : d^2+2 ≤ 2*m)
    (eq : w^2+d^2=(m^2+1)*T^2 ∨ w^2=(m^2+1)*T^2+d^2) :
    d ∣ T ∧ d ∣ w := by
  induction T using Nat.strong_induction_on generalizing w with
  | h T ih =>
    by_cases tp : T = 0
    · subst T
      have h : w^2=d^2 := by
        rcases eq with e|e <;> nlinarith only [e,Nat.zero_le (d^2),Nat.zero_le (w^2)]
      exact ⟨dvd_zero _,(Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [h])⟩
    obtain ⟨lo,hi⟩ := step big (by omega) eq
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le lo
    have sr : r < T := by omega
    have id : ∃ u : ℕ, u^2+w^2=(m^2+1)*r^2+(m^2+1)*T^2 ∧
        (T=m*r+u ∨ m*r=T+u) := by
      rcases le_total (m*r) T with a|a
      · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le a
        exact ⟨u,by rw [hr,e];ring,.inl e⟩
      obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le a
      refine ⟨u,?_,.inr e⟩
      rw [hr]
      nlinarith only [congrArg (fun z : ℕ => z^2) e,congrArg (fun z : ℕ => T*z) e]
    obtain ⟨u,h,rel⟩ := id
    obtain ⟨dr,du⟩ := ih r sr (w:=u) (by omega)
    have dt : d ∣ T := by
      have dm := dvd_mul_of_dvd_right dr m
      rcases rel with h|h
      · rw [h];exact dvd_add dm du
      exact (Nat.dvd_add_iff_left du).mpr (h ▸ dm : d ∣ T+u)
    exact ⟨dt,by rw [hr];exact dvd_add (dvd_mul_of_dvd_right dt _) dr⟩

/-- A factor k dividing the smaller center suffices when the remaining
factor d of the Pell parameter is small relative to k. -/
theorem centre_rigid_factor {X V k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hX : 0 < X)
    (big : d^2+2 ≤ 2*(d*k)) (eq : V+(d*k)^2 = ((d*k)^2+1)*X^2)
    (supp : ∀ p : ℕ, p.Prime → p ∣ V → p ∣ X)
    (div : k ∣ X) (square : ∃ u : ℕ, V=u^2) : V = X^4 := by
  apply centre_rigid (Nat.mul_pos hd hk) hX eq supp _ square
  obtain ⟨T,rfl⟩ := div
  obtain ⟨u,rfl⟩ := square
  have dv : k^2 ∣ u^2 := by
    apply (Nat.dvd_add_iff_left (show k^2 ∣ (d*k)^2 from pow_dvd_pow_of_dvd
      (dvd_mul_left _ _) _)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) _
  obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
  have pell : w^2+d^2=((d*k)^2+1)*T^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hk : 0 < k^2)
    nlinarith only [eq]
  rw [mul_comm d]
  exact Nat.mul_dvd_mul_left k (pell_small big (.inl pell)).1

#print axioms pell_small
#print axioms centre_rigid_factor
end ErdosWoods.Three.Benelux.Shared
