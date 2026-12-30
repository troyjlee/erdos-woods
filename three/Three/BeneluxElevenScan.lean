import Three.BeneluxEndsTrial

/-!
# Finite endpoint test for simultaneous eleventh powers

Write n = p^e b at the selected end, and k = 10e. If the quotient
p^i a with a dividing b^10 is 1 modulo q, then p^k a and p^(k−i)
agree modulo q. For i > 0, the latter residue occurs in a table of
k powers. We store only a bit for its reduction modulo 2053. Any
bucket collision goes to the full comparison. The case i = 0 is
tested directly.

Each supplied bit chooses only which endpoint to use. The row for
the exceptional center 1023 is handled outside this finite test.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

open Ten (times trial)

def primorial : ℕ :=
  0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06

def pick (n : ℕ) := if n.gcd primorial == 1 then n else trial n 2 255

def powers (f : ℕ → Bool) (p : ℕ) : ℕ → Bool
  | 0 => f 1
  | k+1 => f (p^(k+1)) && powers f p k

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => n == 1 && f 1
  | k+1, n =>
    if n == 1 then f 1 else
      let p := pick n
      let e := times n p 16
      scan (fun a => powers (fun b => f (a*b)) p (10*e)) k (n/p^e)

def marks (p q : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => marks p q e ||| (1 <<< ((p^e%q)%2053))

def meets (p q k x : ℕ) : Bool :=
  (x == 1 || x%q != 1) &&
    (((marks p q k >>> (p^k*x%q%2053))%2 == 0) ||
      powers (fun b => b*x == 1 || b*x%q != 1) p k)

def split (q n : ℕ) : Bool :=
  let p := pick n
  let e := times n p 16
  scan (meets p q (10*e)) 4 (n/p^e)

def row (X : ℕ) (right : Bool) : Bool :=
  let a := if right then X+1 else X-1
  let q := if right then X*(X-1) else X*(X+1)
  let n := if a%4 == 2 then a/2 else a
  split (q/2) n

def batch : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | X, mask, k+1 => (X==1023 || row X (mask%2 == 1)) && batch (X+1) (mask/2) k

def Checked (lo hi : ℕ) : Prop :=
  ∀ X, lo≤X → X<hi → X≠1023 → ∃ right : Bool, row X right=true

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
    intro x hx h ne
    rcases eq_or_lt_of_le hx with t|t
    · subst x
      exact ⟨_,by simpa [ne] using b.1⟩
    exact ih b.2 _ t (by omega) ne

end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
