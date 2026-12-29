import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! Independent statements for the large-height Benelux inequality. -/

set_option autoImplicit false
set_option exponentiation.threshold 5000
namespace MeanScaleReference

def abc_bound_strong : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b c : ℕ}, 0 < a → 0 < b → a + b = c → a.Coprime b →
    2^(2^(2^n:ℕ):ℕ) ≤ c → c^31 ≤ ((a*b*c).primeFactors.prod id)^37

def witness : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → 2^4107 < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id) ≤
      (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y=z ∧ x.Coprime y ∧
      b^31 ≤ (2*z)^37 ∧ ((x*y*z).primeFactors.prod id)^37 < z^31

def reduced_gap_lt : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (2 * 2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) <
      min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id)

def exception_bound : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    b^31 < (2 * 2^(2^(2^n:ℕ):ℕ))^37

def above_cutoff : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (2 * 2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤
      min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id)

def finite_exceptions : Prop :=
  {u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
    u.1.primeFactors = u.2.primeFactors ∧
    (u.1+1).primeFactors = (u.2+1).primeFactors ∧
    min (u.2.primeFactors.erase 2 |>.prod id) ((u.2+1).primeFactors.erase 2 |>.prod id) <
      (∏ p ∈ (u.2-u.1).primeFactors.filter (fun p => ¬p ∣ u.2 ∧ ¬p ∣ u.2+1), p)}.Finite

def remaining : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    let r := min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    let q := max (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    1000000000 < b ∧ b^31 < (2*2^(2^(2^n : ℕ) : ℕ))^37 ∧
    2*r^3 < b ∧ 2*r*(r+2)*q ≤ b-a ∧
    (∀ i < 2, 1 < (a+i).primeFactors.card ∧
      ∀ m k : ℕ, m ≠ 0 ∨ k ≠ 0 → (a+i)^m ≠ (b+i)^k) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^3 ∧ ¬ b+1 ∣ (a+1)^4)

def abc_power : Prop :=
  ∀ {q a b c : ℕ}, 2 ≤ q → 0 < a → 0 < b → a + b = c → a.Coprime b →
    2^(2^(2^(78+12*q:ℕ):ℕ):ℕ) ≤ c → c^(q-1) ≤ ((a*b*c).primeFactors.prod id)^q

def upper_cutoff : Prop :=
  ∀ {a b n k T : ℕ}, 0 < a → a < b → (a+1).primeFactors = (b+1).primeFactors →
    (a+1)^(n+(k+1)) ≠ (b+1)^n →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (form a b n k).1.natAbs ≤ T →
    let L := (a+1).log2+1
    let A := L * ((a+2)*(1+2*L)+2)
    k ≤ max (4*(T+1)).log2 (2^(2^(78+12*(2*A) : ℕ) : ℕ))

def upper_size_iff : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let G := fun x y : ℕ => x.gcd y / 2^(x.gcd y).factorization 2
    let T := G a b ^ 2
    let L := (a+1).log2+1
    let A := L * ((a+2)*(1+2*L)+2)
    (∃ n k, 0 < n+k ∧ (form a b n k).1.natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ k ≤ max (4*(T+1)).log2 (2^(2^(78+12*(2*A) : ℕ) : ℕ)) ∧
        n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) ∧
        (form a b n k).1.natAbs ≤ T

def witness_scaled : Prop :=
  ∀ {a b K : ℕ}, 0 < K → 0 < a → a < b → K^4107 < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (b.primeFactors.prod id) ((b+1).primeFactors.prod id) ≤
      K*((b-a)/(a.gcd b * (a+1).gcd (b+1))) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y = z ∧ x.Coprime y ∧
      b^31 ≤ (K*z)^37 ∧ ((x*y*z).primeFactors.prod id)^37 < z^31

def scaled_gap : Prop :=
  ∀ {n K a b : ℕ}, 152 ≤ n → 0 < K → 0 < a → a < b → K^4107 < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (K*2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    K * ((b-a)/(a.gcd b * (a+1).gcd (b+1))) <
      min (b.primeFactors.prod id) ((b+1).primeFactors.prod id)

def allowance_large : Prop :=
  ∀ {n a b : ℕ}, 152 ≤ n → 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (3*2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * A a b)

def allowance_interval : Prop :=
  ∀ {n : ℕ}, 152 ≤ n →
  (∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      1000000000 ≤ b → b^31 < (3*2^(2^(2^n:ℕ):ℕ))^37 →
      let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
      let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
      let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
      17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
        (c (b+1) * ((a+1).gcd (b+1))^2 * A a b)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

end MeanScaleReference
