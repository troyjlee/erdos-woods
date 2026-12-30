import Three.BeneluxEndsTrial

/-!
# Testing only one of the two endpoint quotients

A bit of the supplied mask chooses an endpoint. Its quotient must be
a divisor of the ninth power of the indicated base. If the endpoint
is 2 modulo 4, its quotient is odd, so we can halve the base.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

def powers (f : ℕ → Bool) (p : ℕ) : ℕ → Bool
  | 0 => f 1
  | k+1 => f (p^(k+1)) && powers f p k

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => n == 1 && f 1
  | k+1, n =>
    if n == 1 then f 1 else
      let p := trial n 2 178
      let e := times n p 15
      scan (fun a => powers (fun b => f (a*b)) p (9*e)) k (n/p^e)

def row (X : ℕ) (right : Bool) : Bool :=
  let a := if right then X+1 else X-1
  let q := if right then X*(X-1) else X*(X+1)
  let n := if a%4 == 2 then a/2 else a
  scan (fun u => u == 1 || (2*u)%q != 2 || decide (2^71≤u)) 4 n

def batch : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | X, mask, k+1 => row X (mask%2 == 1) && batch (X+1) (mask/2) k

def Checked (lo hi : ℕ) : Prop :=
  ∀ X, lo≤X → X<hi → ∃ right : Bool, row X right=true

theorem Checked.join {a b c : ℕ} (l : Checked a b) (r : Checked b c) :
    Checked a c := by
  intro x hx h
  rcases lt_or_ge x b with e|e
  · exact l x hx e
  exact r x e h

theorem chunk {lo mask n : ℕ} (b : batch lo mask n = true) : Checked lo (lo+n) := by
  induction n generalizing lo mask with
  | zero => intro x hx h;omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at b
    intro x hx h
    rcases eq_or_lt_of_le hx with t|t
    · rw [←t];exact ⟨_,b.1⟩
    exact ih b.2 _ t (by omega)

end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
