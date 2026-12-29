import Three.BeneluxDescentMove

/-!
# Necessary ranges for failure of either odd-gcd comparison

In a failure the exterior odd gcd H is at least G+2. Compressing
the outside term f and the reduced gap D by this H gives
W=P(f/H) and E=D/H. The two sides of |W-E| are positive and
distinct. The central charge A must fit in their difference,
and the other charge B must fit in W+2E.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem jump {G H : ℕ} (hg : G.Coprime 2) (hh : H.Coprime 2) (bad : G < H) :
    G+2 ≤ H := by
  rw [Nat.coprime_two_right,Nat.odd_iff] at hg hh
  omega

def Necessary (P D f A B G : ℕ) : Prop :=
  (A+1 ≤ P*(f/(G+2)) ∨ (G+2)*(A+P) ≤ D) ∧
  B ≤ P*(f/(G+2)) + 2*(D/(G+2))

private theorem ranges {P D f A B G H : ℕ}
    (bad : G + 2 ≤ H) (hf : 0 < f) (hd : 0 < D)
    (fd : H ∣ f) (dd : H * (D/H) = D)
    (ne : P*(f/H) ≠ D/H)
    (test : A ∣ spread (P*(f/H)) (D/H) ∧ B ∣ P*(f/H)+2*(D/H)) :
    Necessary P D f A B G := by
  have tf := Nat.div_pos (Nat.le_of_dvd hf fd) (show 0 < H by omega)
  have ed : 0 < D/H := Nat.pos_of_mul_pos_left (dd.symm ▸ hd : 0 < H*(D/H))
  have f₀ := Nat.mul_le_mul_left P (Nat.div_le_div_left (a:=f) bad (by omega))
  have d₀ := Nat.div_le_div_left (a:=D) bad (by omega)
  constructor
  · have bound := Nat.le_of_dvd (show 0 < spread (P*(f/H)) (D/H) by unfold spread; omega) test.1
    unfold spread at bound
    have p := Nat.le_mul_of_pos_right P tf
    rcases lt_or_gt_of_ne ne with sm|lg
    · right
      exact (Nat.mul_le_mul bad (show A+P ≤ D/H by omega)).trans_eq dd
    · left
      omega
  · have b := Nat.le_of_dvd (by omega : 0 < P*(f/H)+2*(D/H)) test.2
    omega

theorem upper_failure {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddGcd a b < upperG a b) :
    Necessary (base a b) (gap a b) (a+2) (keep (a+1) (b+1)) (used a b) (oddGcd a b) := by
  exact ranges (jump (oddGcd_coprime ha) (oddGcd_coprime (by omega : 0<a+2)) bad)
    (by omega) (gap_pos lt)
    (oddGcd_dvd _ _).1 (upper_factor a b) (upper_ne ha lt left right) (upper_move ha lt)

theorem lower_failure {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : oddGcd (a+1) (b+1) < lowerG a b) :
    Necessary (base a b) (gap a b) (a-1) (keep a b) (used (a+1) (b+1)) (oddGcd (a+1) (b+1)) := by
  have large := jump (oddGcd_coprime (by omega : 0<a+1))
    (oddGcd_coprime (by omega : 0<a-1)) bad
  have ne : base a b * lowerLow a b ≠ gap a b / lowerG a b := by
    intro h
    have e := (lower_eq ha lt left right h).1
    have p := Nat.le_of_dvd (by omega : 0<a-1) (oddGcd_dvd (a-1) (b-1)).1
    omega
  exact ranges large (by omega) (gap_pos lt)
    (oddGcd_dvd _ _).1 (lower_factor ha lt) ne (lower_move ha lt)

theorem upper_bound {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (low : base a b*((a+2)/(oddGcd a b+2)) ≤ keep (a+1) (b+1))
    (small : gap a b < (oddGcd a b+2)*(keep (a+1) (b+1)+base a b)) :
    oddGcd (a+2) (b+2) ≤ oddGcd a b := by
  by_contra! bad
  have h := (upper_failure ha lt left right bad).1
  omega

theorem lower_bound {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (low : base a b*((a-1)/(oddGcd (a+1) (b+1)+2)) ≤ keep a b)
    (small : gap a b < (oddGcd (a+1) (b+1)+2)*(keep a b+base a b)) :
    oddGcd (a-1) (b-1) ≤ oddGcd (a+1) (b+1) := by
  by_contra! bad
  have h := (lower_failure ha lt left right bad).1
  omega

#print axioms upper_bound
#print axioms lower_bound
end ErdosWoods.Three.Benelux.Descent
