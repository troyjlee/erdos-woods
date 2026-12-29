import Three.BeneluxDescentBound

/-!
# The lattice test for exterior odd gcds

The compressed vector (P f/H,D/H) lies on both congruences
U=V (mod A), U=-2V (mod B), with coprime moduli. Any other
vector on these congruences gives a multiple of HAB as a
determinant against (P f,D). Thus a single small nonzero
determinant proves the corresponding odd gcd inequality.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

def Admissible (A B U V : ℕ) : Prop := U ≡ V [MOD A] ∧ B ∣ U+2*V

theorem spread_iff (x y d : ℕ) : d ∣ spread x y ↔ x ≡ y [MOD d] := by
  refine ⟨?_,spread_dvd⟩
  intro dv
  unfold spread at dv
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add] at dv
    exact (Nat.modEq_iff_dvd' h).mpr dv
  · rw [Nat.sub_eq_zero_of_le h,add_zero] at dv
    exact ((Nat.modEq_iff_dvd' h).mpr dv).symm

theorem Admissible.det {A B U V W E : ℕ}
    (p : Admissible A B U V) (q : Admissible A B W E) (cop : A.Coprime B) :
    A*B ∣ spread (U*E) (W*V) := by
  apply cop.mul_dvd_of_dvd_of_dvd
  · exact spread_dvd ((p.1.mul q.1.symm).trans (by rw [mul_comm V W]))
  · have i := dvd_mul_of_dvd_left p.2 E
    have j := dvd_mul_of_dvd_left q.2 V
    have e := (Nat.modEq_zero_iff_dvd.mpr i).trans (Nat.modEq_zero_iff_dvd.mpr j).symm
    rw [add_mul,add_mul,mul_right_comm 2 V E] at e
    exact spread_dvd (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e)

theorem determinant {A B U V D f H P : ℕ}
    (p : Admissible A B U V)
    (c : A ∣ spread (P*(f/H)) (D/H) ∧ B ∣ P*(f/H)+2*(D/H))
    (cop : A.Coprime B) (ff : H*(f/H) = f) (dd : H*(D/H) = D) :
    H*(A*B) ∣ spread (U*D) (P*f*V) := by
  have s : Admissible A B (P*(f/H)) (D/H) :=
    ⟨(spread_iff _ _ _).mp c.1,c.2⟩
  have d := Nat.mul_dvd_mul_left H (p.det s cop)
  rw [show H * spread (U*(D/H)) (P*(f/H)*V) = spread (U*D) (P*f*V) by
    unfold spread
    rw [mul_add, Nat.mul_sub, Nat.mul_sub, mul_left_comm H U, dd,
      ←mul_assoc H, mul_left_comm H P, ff]] at d
  exact d

theorem separate {x y z w : ℕ} (cop : y.Coprime w) :
    (keep x y).Coprime (used z w) := by
  apply Nat.Coprime.of_dvd _ _ cop
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

theorem upper_det {a b U V : ℕ} (ha : 0 < a) (lt : a < b)
    (aux : Admissible (keep (a+1) (b+1)) (used a b) U V) :
    upperG a b * (keep (a+1) (b+1) * used a b) ∣
      spread (U * gap a b) (base a b * (a+2) * V) :=
  determinant aux (upper_move ha lt) (separate (by simp))
    (part_mul (a+2) (b+2)) (upper_factor _ _)

theorem lower_det {a b U V : ℕ} (ha : 1 < a) (lt : a < b)
    (aux : Admissible (keep a b) (used (a+1) (b+1)) U V) :
    lowerG a b * (keep a b * used (a+1) (b+1)) ∣
      spread (U * gap a b) (base a b * (a-1) * V) :=
  determinant aux (lower_move ha lt) (separate (by simp))
    (part_mul (a-1) (b-1)) (lower_factor ha lt)

/-- A certificate for the upper comparison. No matching assumptions
are needed for this implication. -/
theorem upper_lattice {a b U V : ℕ} (ha : 0 < a) (lt : a < b)
    (aux : Admissible (keep (a+1) (b+1)) (used a b) U V)
    (ne : U * gap a b ≠ base a b * (a+2) * V)
    (small : spread (U * gap a b) (base a b * (a+2) * V) <
      (oddGcd a b + 2) * (keep (a+1) (b+1) * used a b)) :
    oddGcd (a+2) (b+2) ≤ oddGcd a b := by
  by_contra! bad
  have d := upper_det ha lt aux
  have s := Nat.le_of_dvd (show 0 < spread (U * gap a b) (base a b * (a+2) * V) by
    unfold spread; omega) d
  exact small.not_ge ((Nat.mul_le_mul_right _ (jump (oddGcd_coprime ha)
    (oddGcd_coprime (by omega : 0 < a+2)) bad)).trans s)

theorem lower_lattice {a b U V : ℕ} (ha : 1 < a) (lt : a < b)
    (aux : Admissible (keep a b) (used (a+1) (b+1)) U V)
    (ne : U * gap a b ≠ base a b * (a-1) * V)
    (small : spread (U * gap a b) (base a b * (a-1) * V) <
      (oddGcd (a+1) (b+1) + 2) * (keep a b * used (a+1) (b+1))) :
    oddGcd (a-1) (b-1) ≤ oddGcd (a+1) (b+1) := by
  by_contra! bad
  have d := lower_det ha lt aux
  have s := Nat.le_of_dvd (show 0 < spread (U * gap a b) (base a b * (a-1) * V) by
    unfold spread; omega) d
  exact small.not_ge ((Nat.mul_le_mul_right _ (jump
    (oddGcd_coprime (by omega : 0 < a+1)) (oddGcd_coprime (by omega : 0 < a-1)) bad)).trans s)

#print axioms upper_lattice
#print axioms lower_lattice
end ErdosWoods.Three.Benelux.Descent
