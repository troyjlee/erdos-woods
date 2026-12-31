import Three.BeneluxLocator

/-!
# Two short searches for the complementary fourth-power quotient

For t=δ³D, (a+t)⁴=RA and R=ha+δt, necessary conditions are
A ≡ δ⁸D³ (mod a), R ≡ δ(a+t) (mod aD⁴) and R > δ(a+t).
First we search a ≤ 4t, using the lower bound h ≥ D⁵ to limit A.
Then we test the single possible value of A when A < a.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && below f i

theorem in_below {f : Nat → Bool} {i k : Nat} (test : below f k=true)
    (lt : i<k) : f i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at test
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · exact test.1
    exact ih test.2 h

def reject (D δ a A : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let f := Nat.pow u 4
  let R := Nat.div f A
  let b := Nat.mul δ u
  Nat.beq A 0 || !Nat.beq (Nat.mod f A) 0 || Nat.ble R b ||
    !Nat.beq (Nat.mod (Nat.sub R b) (Nat.mul a (Nat.pow D 4))) 0 ||
    !Nat.beq (Nat.gcd a (Nat.mul (Nat.pow δ 4) D)) 1

def residue (D δ a : Nat) : Nat := Nat.mod (Nat.mul (Nat.pow δ 8) (Nat.pow D 3)) a

def shortRow (D δ a : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let k := Nat.div (Nat.pow u 4) (Nat.mul (Nat.pow D 5) (Nat.pow a 2))
  below (fun i => reject D δ a (Nat.add (residue D δ a) (Nat.mul i a))) (Nat.succ k)

def short (D δ : Nat) : Bool :=
  below (fun i => shortRow D δ (Nat.succ i)) (Nat.mul (Nat.mul 4 (Nat.pow δ 3)) D)

def low (D δ a : Nat) : Bool := reject D δ a (residue D δ a)

def shortBoth (i : Nat) := short (Nat.add i 3) 1 && short (Nat.add i 3) 2
def lowBlock (d : Nat) :=
  below (fun i => scan (low (Nat.add d i) 1) 1 1 9 && scan (low (Nat.add d i) 2) 1 1 9) 4

theorem shortChecked : below shortBoth 93 = true := by decide +kernel
theorem block3 : lowBlock 3 = true := by decide +kernel
theorem block7 : lowBlock 7 = true := by decide +kernel
theorem block11 : lowBlock 11 = true := by decide +kernel
theorem block15 : lowBlock 15 = true := by decide +kernel
theorem block19 : lowBlock 19 = true := by decide +kernel
theorem block23 : lowBlock 23 = true := by decide +kernel
theorem block27 : lowBlock 27 = true := by decide +kernel
theorem block31 : lowBlock 31 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
