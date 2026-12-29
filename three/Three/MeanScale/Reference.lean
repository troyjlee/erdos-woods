import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Independent statements for the meanscale three-term bound -/

set_option autoImplicit false
namespace MeanScaleReference
open Real

def radical : Prop :=
  ∀ N : ℕ, 2 ≤ N → ((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723 ≤ log N →
    N^2501 < ((N^3-N).primeFactors.prod id)^2500

def inclusion : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    log (y+1:ℕ) < ((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723

def counterexample : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    log (y+1:ℕ) < ((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723 ∧
      ((y+1:ℕ):ℝ) < exp (((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723)

def centres : Prop :=
  ∀ M N : ℕ, 2 ≤ M → M < N →
    (∀ i < 3, (N-1+i).primeFactors ⊆ (M-1+i).primeFactors) →
    log N < ((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723

def natural : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    y+1 < 2^(2^214723)

/-- An independent numerical check with the fine tolerance written out. -/
def certificate_floor : Prop :=
  ∀ {L t : ℝ} {E : ℕ}, 0 < L → 0 < t →
    (((3675:ℕ):ℝ) / ((1000:ℕ):ℝ) * (L * (((708:ℕ):ℝ) / ((100:ℕ):ℝ) / t ^ 3)) /
      (((6780:ℕ):ℝ) / ((10000:ℕ):ℝ) * L *
        (((4932068397464333222115811781477581983858267863278688155991040:ℕ):ℝ) / ((2:ℕ):ℝ) ^ 4532))) ^ 2 ≤
      (((4932068397464333222115811781477581983858267863278688155991040:ℕ):ℝ) /
        ((2:ℕ):ℝ) ^ 4532) / ((3:ℕ):ℝ) →
    t^99 * (((4:ℕ):ℝ) * ((10:ℕ):ℝ)^23 * ((298000:ℕ):ℝ)^5) ≤
      ((3:ℕ):ℝ) / ((2:ℕ):ℝ) * ((2:ℕ):ℝ)^E → 214723 ≤ E

def finite : Prop :=
  {u : ℕ × ℕ | u.1 < u.2 ∧ ∀ i < 3, (u.2+i).primeFactors ⊆ (u.1+i).primeFactors}.Finite

/-- The interval check combines the separate lower and upper proofs. -/
def ordered_interval : Prop :=
  ∀ {x y : ℕ}, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    0 < x ∧ 2^56 < y ∧
      log (y+1:ℕ) < ((7:ℕ):ℝ)/((12:ℕ):ℝ) * ((2:ℕ):ℝ)^214723 ∧
      y+1 < 2^(2^214723)

def ordered_interval_iff : Prop :=
  (∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y) ↔
    ∀ x y : ℕ, 0 < x → x < y → 2^56 < y → y+1 < 2^(2^214723) →
      ¬ (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)

/-- Independent optimum for the three multiplicities, with an
integer slope in millionths and real mixture weights. -/
def optimal : Prop :=
  IsLeast {p : ℕ | ∃ (m : ℕ) (a b : Fin m → ℕ) (w : Fin m → ℝ) (n : Fin m → ℕ → ℕ),
    (∀ i, 0 < a i ∧ a i < b i ∧ b i ≤ 24) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i e, 0 < e → ∃ x y z : ℕ, x ≤ n i e ∧ y ≤ n i e ∧ z ≤ n i e ∧
      e = x + a i * y + b i * z) ∧
    (∀ e : ℕ, 0 < e →
      ((1000000 : ℕ) : ℝ) * (∑ i, w i * n i e) ≤ ((1000000 : ℕ) : ℝ) + (p : ℝ) * ((e : ℝ) - 1))} 113106

/-! Two-term reduction. The bound in the premise of sufficient is conjectural. -/

def gap_dvd : Prop :=
  ∀ a b : ℕ, Nat.gcd a b * Nat.gcd (a+1) (b+1) *
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ∣ b-a

def determinant : Prop :=
  ∀ {a b : ℕ}, a < b →
    (b / Nat.gcd a b) * ((a+1) / Nat.gcd (a+1) (b+1)) =
    (a / Nat.gcd a b) * ((b+1) / Nat.gcd (a+1) (b+1)) +
      (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1))

def obstruction : Prop :=
  ∀ {x y : ℕ}, x < y → 2 < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    (∏ p ∈ y.primeFactors.erase 2, p) <
      (∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p) ∨
    (∏ p ∈ (y+2).primeFactors.erase 2, p) <
      (∏ p ∈ ((y+1)-(x+1)).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2), p)

def sufficient : Prop :=
  (∀ a b : ℕ, 0 < a → a < b → a.primeFactors = b.primeFactors →
    (a+1).primeFactors = (b+1).primeFactors →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤
      min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)) →
  ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def dependent_iff : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    ((x.primeFactors = y.primeFactors ∧
      (x+1).primeFactors = (y+1).primeFactors ∧
      ∃ i m n : ℕ, i < 2 ∧ (m ≠ 0 ∨ n ≠ 0) ∧ (x+i)^m = (y+i)^n) ↔
      (y+1 = (x+1)^2 ∧ ∃ k : ℕ, x+2 = 2^k))

def dependent_bound : Prop :=
  ∀ {x y i m n : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    i < 2 → (m ≠ 0 ∨ n ≠ 0) → (x+i)^m = (y+i)^n →
    (∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p) ≤
      min (∏ p ∈ y.primeFactors.erase 2, p) (∏ p ∈ (y+1).primeFactors.erase 2, p)

def search_bound : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    let r := min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    let q := max (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    2*r^3 < b ∧ 2*r*(r+2)*q ≤ b-a

def initial_bound : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    b ≤ 1000000 →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤
      min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)

end MeanScaleReference
