import Three.BeneluxReduced

/-!
# The unused part of each column gcd

Only gcd(b/g,g) of the common factor g = gcd(a,b) can be used toward
the quadratic divisibility b | m a². Retaining the rest of each column
gives a multiplicative saving in the fresh prime bound.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def used (a b : ℕ) := (high a b).gcd (a.gcd b)
def unused (a b : ℕ) := a.gcd b / used a b

theorem split (a b : ℕ) : used a b * unused a b = a.gcd b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem unused_dvd (a b : ℕ) : unused a b ∣ a.gcd b :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem charge {a b m : ℕ} (ha : 0 < a) (h : b ∣ m*a^2) :
    high a b ∣ m*used a b := by
  have d : b ∣ m*(a.gcd b)^2 := by
    rw [← Nat.pow_gcd_pow, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h (dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0)) m)
  have r : high a b ∣ m*a.gcd b := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left b ha)
    rw [high_mul, mul_left_comm, ← sq]
    exact d
  unfold used
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) r

theorem amplified {a b m : ℕ} (ha : 0 < a) (h : b ∣ m*a^2) :
    b * unused a b ∣ m*(a.gcd b)^2 := by
  calc b * unused a b = (high a b * a.gcd b) * unused a b := by
          rw [mul_comm (high a b),high_mul]
       _ ∣ (m*used a b * a.gcd b) * unused a b :=
          mul_dvd_mul (mul_dvd_mul (charge ha h) (dvd_refl _)) (dvd_refl _)
       _ = m*(used a b * unused a b)*a.gcd b := by ring
       _ = m*(a.gcd b)^2 := by rw [split]; ring

/-- All decreasing primes and their common part survive. -/
theorem falling {a b : ℕ} (ha : 0 < a) :
    (low a b).gcd (a.gcd b) ∣ unused a b := by
  have c := (primitive ha (dvd_refl (high a b))).symm
  refine (Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ (a.gcd b)) c).dvd_of_dvd_mul_left ?_
  rw [show (high a b).gcd (a.gcd b)*unused a b = a.gcd b from split a b]
  exact Nat.gcd_dvd_right _ _

theorem drop_rad {a b : ℕ} (ha : 0 < a)
    (same : a.primeFactors = b.primeFactors) :
    rad (low a b) ∣ unused a b := by
  have h : (low a b).primeFactors ⊆ (a.gcd b).primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have pa := dv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
    have pb := Nat.dvd_of_mem_primeFactors
      (same.subset (Nat.mem_primeFactors.mpr ⟨pr,pa,ha.ne'⟩))
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_gcd pa pb,(Nat.gcd_pos_of_pos_left _ ha).ne'⟩
  exact (Nat.dvd_gcd (Nat.prod_primeFactors_dvd _) ((Finset.prod_dvd_prod_of_subset _ _ id h).trans
    (Nat.prod_primeFactors_dvd _))).trans (falling ha)

/-- A simultaneous multiplier must pay both unused factors. -/
theorem cost {a b m : ℕ} (ha : 0 < a) (lt : a < b) (hm : 0 < m)
    (first : b ∣ m*a^2) (second : b+1 ∣ m*(a+1)^2) :
    gap a b ^ 2 * (unused a b * unused (a+1) (b+1)) < m := by
  let g := a.gcd b
  let h := (a+1).gcd (b+1)
  have hb : 0 < b := ha.trans lt
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ (by omega)
  have co : (b*unused a b).Coprime ((b+1)*unused (a+1) (b+1)) := by
    have p : b.Coprime (b+1) := by simp
    have d := (unused_dvd a b).trans (Nat.gcd_dvd_right _ _)
    have e := (unused_dvd (a+1) (b+1)).trans (Nat.gcd_dvd_right _ _)
    exact (p.mul_right (p.of_dvd_right e)).mul_left
      ((p.of_dvd_left d).mul_right (Nat.Coprime.of_dvd d e p))
  have d : b*unused a b*((b+1)*unused (a+1) (b+1)) ∣ m*(g*h)^2 := by
    apply co.mul_dvd_of_dvd_of_dvd
    · rw [mul_pow,← mul_assoc]
      exact dvd_mul_of_dvd_left (amplified ha first) _
    · rw [mul_comm g h,mul_pow,← mul_assoc]
      exact dvd_mul_of_dvd_left (amplified (by omega) second) _
  have bound := Nat.le_of_dvd (by positivity : 0 < m*(g*h)^2) d
  apply Nat.lt_of_mul_lt_mul_left (a:=b*(b+1))
  calc b*(b+1)*(gap a b^2 * (unused a b * unused (a+1) (b+1))) =
          b*unused a b*((b+1)*unused (a+1) (b+1))*gap a b^2 := by ring
       _ ≤ m*(g*h)^2*gap a b^2 := Nat.mul_le_mul_right _ bound
       _ = m*(b-a)^2 := by rw [mul_assoc,← mul_pow,show g*h*gap a b=b-a from gap_mul a b]
       _ < b*(b+1)*m := by
          rw [mul_comm m]
          exact Nat.mul_lt_mul_of_pos_right ((Nat.pow_le_pow_left (Nat.sub_le b a) 2).trans_lt
            (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hb)) hm

/-- The multiplier suffices even enlarged by all primes that decrease. -/
theorem fresh_bound {a b m : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (hm : 0 < m) (first : b ∣ m*a^2) (second : b+1 ∣ m*(a+1)^2)
    (small : m ≤ (min (oddRad b) (oddRad (b+1)))^2 * rad (base a b)) :
    fresh a b < min (oddRad b) (oddRad (b+1)) := by
  have d : rad (base a b) ∣ unused a b * unused (a+1) (b+1) := by
    have cp := Nat.Coprime.of_dvd
      (show low a b ∣ a from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      (show low (a+1) (b+1) ∣ a+1 from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      (show a.Coprime (a+1) by simp)
    unfold base rad
    rw [Nat.primeFactors_mul (low_pos ha).ne' (low_pos (Nat.succ_pos _)).ne',
      Finset.prod_union cp.disjoint_primeFactors]
    exact mul_dvd_mul (drop_rad ha left) (drop_rad (by omega) right)
  have pos : 0 < unused a b * unused (a+1) (b+1) := Nat.mul_pos
    (Nat.pos_of_dvd_of_pos (unused_dvd _ _) (Nat.gcd_pos_of_pos_left _ ha))
    (Nat.pos_of_dvd_of_pos (unused_dvd _ _) (Nat.gcd_pos_of_pos_left _ (by omega)))
  exact (fresh_le_gap lt).trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_right ((cost ha lt hm first second).trans_le
      (small.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd pos d))))))

/-- Separate lower bounds for the two quadratic multipliers. -/
theorem costs {a b m n : ℕ} (ha : 0 < a) (lt : a < b)
    (hm : 0 < m) (hn : 0 < n) (first : b ∣ m*a^2) (second : b+1 ∣ n*(a+1)^2)
    (sep : 0 < distance a b) :
    (a+1).gcd (b+1) * gap a b < m * (base a b + gap a b) ∧
    a.gcd b * gap a b < n * distance a b := by
  have f := charge ha first
  have s := charge (by omega) second
  unfold used at f s
  rw [(shifts ha lt).1] at f
  rw [(shifts ha lt).2] at s
  have st := steps lt
  have gp := gap_pos lt
  constructor
  · have d := f.trans (mul_dvd_mul (dvd_refl m) (Nat.gcd_dvd_right _ _))
    have h := Nat.le_of_dvd (Nat.mul_pos hm (Nat.add_pos_right _ gp)) d
    rw [st.1] at h
    have := low_pos (b:=b) ha
    omega
  · have d := s.trans (mul_dvd_mul (dvd_refl n) (Nat.gcd_dvd_right _ _))
    have h := Nat.le_of_dvd (Nat.mul_pos hn sep) d
    rw [st.2] at h
    have : 0 < low (a+1) (b+1) := low_pos (Nat.succ_pos a)
    omega

/-- Above the square family height, both individual multipliers are large. -/
theorem tall {a b m n : ℕ} (ha : 0 < a) (lt : a < b)
    (hm : 0 < m) (hn : 0 < n) (first : b ∣ m*a^2) (second : b+1 ∣ n*(a+1)^2)
    (high : (a+1)^2 < b+1) :
    (a+1).gcd (b+1) < 2*m ∧ a.gcd b < n := by
  have d : base a b < gap a b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a.gcd b * (a+1).gcd (b+1))
    rw [gap_mul, base, mul_mul_mul_comm, low_mul, low_mul]
    nlinarith [Nat.sub_add_cancel lt.le]
  have ⟨l,r⟩ := costs ha lt hm hn first second (by unfold distance; omega)
  have le : distance a b ≤ gap a b := by unfold distance; omega
  refine ⟨Nat.lt_of_mul_lt_mul_right (l.trans_le ?_),
    Nat.lt_of_mul_lt_mul_right (r.trans_le (Nat.mul_le_mul_left n le))⟩
  rw [mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left m (by omega)

#print axioms tall
#print axioms cost
#print axioms fresh_bound
end ErdosWoods.Three.Benelux.Reduced
