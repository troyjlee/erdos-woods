module

public import Large.Data
public import Large.Deep

/-!
# Test for three consecutive integers through 2^56

The least radical s occurs at m. If s^3 is insufficient, the three
possible placements of m each require two neighbouring radical bounds.
First try the short wheel, falling back to the big wheel only if needed.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

def side (f : Nat → Nat) (s m a b : Nat) : Bool :=
  let t := s * f a
  Nat.ble (2*m) (t*s) || Nat.ble (2*m) (t*f b)

def trio (f : Nat → Nat) (s m : Nat) : Bool :=
  side f s m (m-1) (m-2) && side f s m (m+1) (m+2) &&
  Nat.ble (2*m) (s*f (m-1)*f (m+1))

def screen (s m : Nat) : Bool :=
  Nat.ble m 6 || Nat.ble (2*m) (s*s*s) ||
  trio (Four.Screen.near s) s m || trio (largeNear bigWheel s) s m

def visit : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => false
  | r+1, s, m, ps =>
    Nat.ble 72057594037927939 m ||
      match ps with
      | [] => screen s m
      | p :: qs => visit r s m qs && visit r s (m*p) (p :: qs)

def factors (s : Nat) : List Nat :=
  let t := s / Nat.gcd s tinyWheel
  let ps := smallPrimes.filter fun p => Nat.beq (s % p) 0
  bif Nat.beq t 1 then ps else t :: ps

def row (s : Nat) : Bool :=
  let t := s / Nat.gcd s tinyWheel
  !(Nat.beq (Nat.gcd t tinyWheel) 1) || visit 70 s s (factors s)

/-- A short contiguous group of least-radical rows. -/
def batch (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row (a+n) && batch a n

/-- All rows in the half-open interval from `a` to `b` pass. -/
def Checked (a b : Nat) : Prop := ∀ s : Nat, a ≤ s → s < b → row s = true

theorem fromBatch (a n : Nat) (h : batch a n = true) : Checked a (a+n) := by
  intro s hs hi
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases e : s = a+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

theorem append {a b c : Nat} (x : Checked a b) (y : Checked b c) : Checked a c := by
  intro s hs hi
  by_cases h : s < b
  · exact x s hs h
  exact y s (by omega) hi

theorem fromVisit (s : Nat) (h : visit 70 s s (factors s) = true) : Checked s (s+1) := by
  intro a ha hb
  have : a = s := by omega
  subst a
  simp only [row, h, Bool.or_true]

theorem fork {r s m p : Nat} {ps : List Nat}
    (x : visit r s m ps = true) (y : visit r s (m*p) (p::ps) = true) :
    visit (r+1) s m (p::ps) = true := by
  simp only [visit, x, y, Bool.and_true, Bool.or_true]

end ErdosWoods.Comparison.ThreeRange
