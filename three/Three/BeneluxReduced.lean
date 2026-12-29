import Three.BeneluxGap

/-!
# Local conditions on the reduced gap

After dividing each column by its gcd, let u,v be the first row and r,s
the second. Write P = uv. The prime supports of r and s are constrained
by P+D and |P-D|, respectively. The gcd identities keep multiplicities
up to the smaller valuation of the column. They require no support
assumption.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def low (a b : ℕ) := a / a.gcd b
def high (a b : ℕ) := b / a.gcd b
def gap (a b : ℕ) := (b-a)/(a.gcd b * (a+1).gcd (b+1))
def base (a b : ℕ) := low a b * low (a+1) (b+1)
def distance (a b : ℕ) := (base a b-gap a b)+(gap a b-base a b)

theorem low_mul (a b : ℕ) : a.gcd b * low a b = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)

theorem high_mul (a b : ℕ) : a.gcd b * high a b = b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)

theorem low_pos {a b : ℕ} (ha : 0 < a) : 0 < low a b :=
  Nat.pos_of_mul_pos_left ((low_mul a b).symm ▸ ha : 0 < a.gcd b * low a b)

theorem gap_mul (a b : ℕ) : a.gcd b * (a+1).gcd (b+1) * gap a b = b-a :=
  Nat.mul_div_cancel' ((dvd_mul_right _ _).trans (gap_dvd a b))

theorem gap_pos {a b : ℕ} (lt : a < b) : 0 < gap a b :=
  Nat.pos_of_mul_pos_left ((gap_mul a b).symm ▸ Nat.sub_pos_of_lt lt :
    0 < a.gcd b * (a+1).gcd (b+1) * gap a b)

theorem steps {a b : ℕ} (lt : a < b) :
    high a b = low a b + (a+1).gcd (b+1)*gap a b ∧
    high (a+1) (b+1) = low (a+1) (b+1) + a.gcd b*gap a b := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a (by omega : 0 < b))
    rw [high_mul, mul_add, low_mul, ← mul_assoc, gap_mul]
    omega
  · apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right (a+1) (Nat.succ_pos b))
    rw [high_mul, mul_add, low_mul, ← mul_assoc, mul_comm ((a+1).gcd (b+1)), gap_mul]
    omega

theorem primitive {a b d : ℕ} (ha : 0 < a) (hd : d ∣ high a b) :
    d.Coprime (low a b) :=
  Nat.Coprime.of_dvd_left hd (Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left b ha)).symm

private theorem cop_gap {a b d c D : ℕ} (ha : 0 < a) (hd : d ∣ high a b)
    (step : high a b = low a b + c*D) :
    d.Coprime (low a b * D) := by
  have co := primitive ha hd
  refine co.mul_right ?_
  have dvd : d.gcd D ∣ low a b :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right d D) c)).mpr
      (step ▸ (Nat.gcd_dvd_left d D).trans hd)
  exact (Nat.dvd_one.mp (co ▸ Nat.dvd_gcd (Nat.gcd_dvd_left d D) dvd :
    d.gcd D ∣ 1))

private theorem shift {a b t c D P : ℕ} (ha : 0 < a)
    (step : high a b = low a b + c*D)
    (eq : high a b * t = P + a.gcd b*(low a b*D) ∨
          high a b * t + P = a.gcd b*(low a b*D)) :
    (high a b).gcd (a.gcd b) = (high a b).gcd P := by
  have iff (d : ℕ) (hd : d ∣ high a b) : d ∣ a.gcd b ↔ d ∣ P := by
    have co := cop_gap ha hd step
    have dv := dvd_mul_of_dvd_left hd t
    have e : d ∣ a.gcd b*(low a b*D) ↔ d ∣ P := by
      rcases eq with e|e
      · rw [e] at dv
        exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr dv,
          fun h => (Nat.dvd_add_iff_right h).mpr dv⟩
      · rw [← e, ← Nat.dvd_add_iff_right dv]
    exact ⟨fun h => e.mp (dvd_mul_of_dvd_left h _), fun h => co.dvd_of_dvd_mul_right (e.mpr h)⟩
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((iff _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((iff _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

/-- Exact local shifts, before passage to radicals. -/
theorem shifts {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    (high a b).gcd (a.gcd b) = (high a b).gcd (base a b + gap a b) ∧
    (high (a+1) (b+1)).gcd ((a+1).gcd (b+1)) =
      (high (a+1) (b+1)).gcd (distance a b) := by
  have st := steps lt
  have det : high a b * low (a+1) (b+1) = low a b * high (a+1) (b+1) + gap a b :=
    determinant lt
  constructor
  · apply shift (t := low (a+1) (b+1)) ha st.1
    left
    rw [det, st.2]
    unfold base
    ring
  · apply shift (t := low a b) (Nat.succ_pos _) st.2
    rw [st.1] at det
    unfold distance base
    rw [add_mul, mul_right_comm ((a+1).gcd (b+1)), mul_assoc] at det
    rw [mul_comm (high (a+1) (b+1))]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem high_support {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors) :
    rad (high a b) ∣ (high a b).gcd (a.gcd b) := by
  have h : (high a b).primeFactors ⊆ (a.gcd b).primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have pb := dv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b))
    have pa := Nat.dvd_of_mem_primeFactors
      (same.symm.subset (Nat.mem_primeFactors.mpr ⟨pr,pb,(ha.trans lt).ne'⟩))
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_gcd pa pb,(Nat.gcd_pos_of_pos_left _ ha).ne'⟩
  exact Nat.dvd_gcd (Nat.prod_primeFactors_dvd _) ((Finset.prod_dvd_prod_of_subset _ _ id h).trans
    (Nat.prod_primeFactors_dvd _))

/-- The two rising quotients are supported on the neighbours of the reduced gap
at distance P. This includes both nondividing columns. -/
theorem neighbours {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    rad (high a b) ∣ base a b + gap a b ∧
    rad (high (a+1) (b+1)) ∣ distance a b := by
  have l := high_support ha lt left
  have r := high_support (by omega) (by omega) right
  rw [(shifts ha lt).1] at l
  rw [(shifts ha lt).2] at r
  exact ⟨l.trans (Nat.gcd_dvd_right _ _), r.trans (Nat.gcd_dvd_right _ _)⟩

theorem square_or_separated {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    (b+1 = (a+1)^2 ∧ gap a b = 1) ∨ 2 ≤ distance a b := by
  have h := (steps lt).2
  have gp := gap_pos lt
  have pu := Nat.gcd_pos_of_pos_left b ha
  have pv : 0 < low (a+1) (b+1) := low_pos (by omega)
  by_cases zero : base a b = gap a b
  · left
    have one : low a b = 1 := by
      have d : low a b ∣ gap a b := zero ▸ dvd_mul_right _ _
      have v : low a b ∣ high a b := by
        rw [(steps lt).1]
        exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right d _)
      exact (Nat.gcd_self _).symm.trans (primitive ha v)
    have two : low (a+1) (b+1) = 1 := by
      have d : low (a+1) (b+1) ∣ gap a b := zero ▸ dvd_mul_left _ _
      have v : low (a+1) (b+1) ∣ high (a+1) (b+1) := by
        rw [h]; exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right d _)
      exact (Nat.gcd_self _).symm.trans (primitive (by omega) v)
    unfold base at zero
    rw [one,two,one_mul] at zero
    have ea := low_mul a b
    have eb := low_mul (a+1) (b+1)
    rw [one,mul_one] at ea
    rw [two,mul_one] at eb
    refine ⟨?_,zero.symm⟩
    calc b+1 = _ := (high_mul (a+1) (b+1)).symm
         _ = (a+1)^2 := by rw [h,two,← zero,ea,eb]; ring
  · right
    have pr := high_support (by omega) (by omega) right
    rw [(shifts ha lt).2] at pr
    have one : high (a+1) (b+1) ≠ 1 := by have := Nat.mul_pos pu gp; omega
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd one
    have pos : 0 < high (a+1) (b+1) := by omega
    have sub : p ∣ rad (high (a+1) (b+1)) := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨pp,pd,pos.ne'⟩)
    exact pp.two_le.trans (Nat.le_of_dvd (show 0 < distance a b by unfold distance; omega)
      (sub.trans (pr.trans (Nat.gcd_dvd_right _ _))))

#print axioms shifts
#print axioms neighbours
#print axioms square_or_separated
end ErdosWoods.Three.Benelux.Reduced
