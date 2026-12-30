import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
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

def dividing_interval : Prop :=
  ∀ {x y : ℕ}, x < y → (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ i < 3, x+i ∣ y+i) → 1000 ≤ x ∧ 2^56 < y ∧ y+1 < 2^(2^214723) ∧
    4 ≤ (x*(x+2)).primeFactors.card ∧ 6 ≤ (x*(x+1)*(x+2)).primeFactors.card ∧
    (∃ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧ (if i=1 then 9 else 22)*(x+i).factorization p < (y+i).factorization p) ∧
    (¬ y∣x^7 ∧ ¬ y+2∣(x+2)^7) ∧
    (¬(y∣x^11 ∧ y+2∣(x+2)^11)) ∧
    (∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      11*(x+i).factorization p < (y+i).factorization p) ∧
    (¬(y+1)^7 ∣ (x+1)^61) ∧
    (∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 61*(x+1).factorization p < 7*(y+1).factorization p) ∧
    (2^268≤x+1 → ¬(y+1)^4∣(x+1)^35) ∧
    (2^5429≤x+1 → ¬(y+1)^9∣(x+1)^79) ∧
    ((x+1)^2 ∣ y+1 → ¬ y+1 ∣ (x+1)^9) ∧
    (∃ s : ℕ, 1155 ≤ s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      3 ≤ (s+1).primeFactors.card ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)) ∧
      (y+1 ∣ (x+1)^10 →
        (x+1)^16 < 2^18*s^19 ∧ (x+1)^73 < 2^37*(y+1)^19 ∧ (y+1)^2 < 1025*(x+1)^15) ∧
      (y+1 ∣ (x+1)^10 → ¬y+1 ∣ (x+1)^9 →
        let N := if 2∣s then s/2-1 else s-2
        ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p ∧
          N.factorization p=2*(x+1).factorization p ∧ p^(4*N.factorization p)<N^3) ∧
      (y+1 ∣ (x+1)^9 →
        ((x+1)^4 < 4*s^3 ∧ (x+1)^13 < 33*(y+1)^3 ∧ (y+1)^3 < 33*(x+1)^17) ∧
        (128*(x+1)^8 < s^5 ∧ 4*(x+1)^23 < (y+1)^5 ∧ 4*(y+1)^5 < (x+1)^27) ∧
        (1024*(x+1)^22<s^13 ∧ (x+1)^61 < 8*(y+1)^13 ∧ (y+1)^13 < 8*(x+1)^69) ∧
        (32768*(x+1)^26<s^15 ∧ (x+1)^71 < (y+1)^15 ∧ (y+1)^15 < (x+1)^79) ∧
        ((x+1)^14<2^7*s^8 ∧ (x+1)^38<2^15*(y+1)^8 ∧ (y+1)^8<2^15*(x+1)^42) ∧
        (x+1<2^175*((y+1)^7/((y+1)^7).gcd ((x+1)^61))^8 ∧
          x+1<2^175*((x+1)^9/((x+1)^9).gcd ((y+1)^7))^8) ∧
        ((¬ y∣x^12) ∧ (¬ y+2∣(x+2)^12) ∧ ¬(y∣x^22 ∧ y+2∣(x+2)^22)) ∧
        (¬ (x+1)^9 ∣ (y+1)^7) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
          61*(x+1).factorization p < 7*(y+1).factorization p ∧
          7*(y+1).factorization q < 9*(x+1).factorization q) ∧
        (2^268≤x+1 → ¬(x+1)^5∣(y+1)^4) ∧
        (2^5429≤x+1 → ¬(x+1)^11∣(y+1)^9) ∧
        (2∣x+1 → 2^297<x+1 ∧ (60∣x+1 ∨ 8∣x+1) ∧
          (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)) ∧
        (2∣x+1 → ¬60∣x+1 → 6 ≤ (x+1).primeFactors.card ∧
          10 ≤ (x*(x+1)*(x+2)).primeFactors.card) ∧
        (2∣x+1 → ¬60∣x+1 → 8∣x+1 ∧ 2^799<x+1 ∧
          (¬y∣x^227) ∧ (¬y+2∣(x+2)^227) ∧ ¬(y∣x^454 ∧ y+2∣(x+2)^454)) ∧
        ((x+1)%2=1 → s%4=2 → 2^938<x+1 ∧
          ((x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39) ∧
          (¬y∣x^215) ∧ (¬y+2∣(x+2)^215) ∧ ¬(y∣x^430 ∧ y+2∣(x+2)^430)) ∧
        (s%2=0 → 2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)) ∧
        (s%2=0 → 2^67*(x+1)^130<s^67 ∧ (x+1)^331<(y+1)^67 ∧ (y+1)^67<(x+1)^339) ∧
        ((∀ p : ℕ, p.Prime → ¬p^4∣x+1) →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
            (y+1).factorization p=9*(x+1).factorization p ∧
            (y+1).factorization q=(x+1).factorization q) ∧
        (Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
          (y+1).factorization p=9*(x+1).factorization p ∧
          (y+1).factorization q=(x+1).factorization q))) ∧
    (∀ i j a b m n : ℕ, i<j → j<3 → y+i=(x+i)*a^m → y+j=(x+j)*b^n →
      Nat.Coprime 6 (m.gcd n) ∧ (64*(y-x) ≤ x^11 → m.Coprime n)) ∧
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 8 else 7)*(x+i).factorization p < (y+i).factorization p

def filtered_score_interval : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
      let D := (b-a)/(a.gcd b * (a+1).gcd (b+1))
      let P := fun x y : ℕ =>
        let K := fun s N d : ℕ => Squarefree d ∧ d ∣ N ∧ ∃ z : ℕ, (2*d*z^2)%s = 2%s
        ∃ s : ℕ, 1154 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
          (∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
            q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ (2*d*z^2)%(s*(x+1)*q) = 2%(s*(x+1)*q)) ∧
          (∃ a b c : ℕ, K s (s+1) a ∧ K s (s-2) b ∧
            K s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1 ∧
            (s%2 = 1 → b%4 = 1) ∧ (∃ z : ℕ, (2*a*z^2)%(x+1) = 2%(x+1)) ∧
            (∃ z : ℕ, (2*c*z^2)%(x+1) = 2%(x+1)) ∧ (∃ z : ℕ, (2*b*z^2)%a = 2%a) ∧
            (∃ z : ℕ, (2*b*z^2)%c = 2%c)) ∧
          (¬∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2) ∧
          3 ≤ (s+1).primeFactors.card ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)) ∧
          ¬ y ∣ x^6 ∧ ¬ y+1 ∣ (x+1)^7 ∧ ¬ y+2 ∣ (x+2)^6
      4 ≤ D → (min (a.gcd b) ((a+1).gcd (b+1)))^4 < 32*D^4 →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → ¬ b+1 ∣ (a+1)^4) → (a+1 ∣ b+1 → ¬ b ∣ a^4) →
      (a ∣ b → a+1 ∣ b+1 → P a b ∨ P (a-1) (b-1)) →
      S (a+2) (b+2) ≤ S a b ∧ S (a-1) (b-1) ≤ S (a+1) (b+1)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def score_interval : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
      let D := (b-a)/(a.gcd b * (a+1).gcd (b+1))
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*D →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      S (a+2) (b+2) ≤ S a b ∧ S (a-1) (b-1) ≤ S (a+1) (b+1)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def refined_size_interval : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
      let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
      let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
      let B := fun u v : ℕ =>
        if A u v ≤ (R u v)^2 then (R u v)^2 else max (A u v) (4*(R u v)^2)
      let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*D a b →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * B (a+1) (b+1))
        (c (b+1) * ((a+1).gcd (b+1))^2 * B a b)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def size_interval : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
      let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
      let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*D a b →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
        (c (b+1) * ((a+1).gcd (b+1))^2 * A a b)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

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

def Shared.split : Prop :=
  ∀ {x y : ℕ}, x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    let L := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p
    let R := ∏ p ∈ ((y+1)-(x+1)).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    let E := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    L = (∏ p ∈ (y+2).primeFactors.erase 2, p) * E ∧ R = (∏ p ∈ y.primeFactors.erase 2, p) * E

def Shared.common : Prop :=
  ∀ {x y : ℕ}, x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    let L := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p
    let R := ∏ p ∈ ((y+1)-(x+1)).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    let E := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    Nat.gcd L R = E

def Shared.project : Prop :=
  ∀ {x y : ℕ}, x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    let L := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p
    let R := ∏ p ∈ ((y+1)-(x+1)).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    Nat.gcd L (y+2) = (∏ p ∈ (y+2).primeFactors.erase 2, p) ∧ Nat.gcd R y = (∏ p ∈ y.primeFactors.erase 2, p)

def Shared.obstruction : Prop :=
  ∀ {x y : ℕ}, x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    2 < y →
    let L := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1), p
    let R := ∏ p ∈ ((y+1)-(x+1)).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    (∏ p ∈ y.primeFactors.erase 2, p) < Nat.gcd L (y+2) ∨ (∏ p ∈ (y+2).primeFactors.erase 2, p) < Nat.gcd R y

def Shared.sufficient : Prop :=
  (∀ a b : ℕ, 0 < a → a < b → 6 ∣ b-a → a.primeFactors = b.primeFactors →
    (a+1).primeFactors = (b+1).primeFactors →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    Nat.gcd F (b+2) ≤ (∏ p ∈ b.primeFactors.erase 2, p) ∧
    Nat.gcd F (b-1) ≤ (∏ p ∈ (b+1).primeFactors.erase 2, p)) →
  ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def Shared.determinant_identity : Prop :=
  ∀ x y : ℕ,
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    u*v*w*C = Nat.gcd u w * (y-x)

def Shared.outside_dvd : Prop :=
  ∀ {x y : ℕ}, x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    let E := ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1 ∧ ¬p ∣ y+2), p
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    E ∣ C

def Shared.stable : Prop :=
  ∀ {x y p : ℕ}, 0 < x → x < y → p.Prime →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    p ∣ C →
    ∀ i < 3, (x+i).factorization p = (y+i).factorization p

def Shared.multiplier : Prop :=
  ∀ {x y m : ℕ}, 0 < x → x < y → 0 < m →
    (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    (∀ i < 3, y+i ∣ m*(x+i)^2) →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let W := fun a b : ℕ => Nat.gcd a b / Nat.gcd (b / Nat.gcd a b) (Nat.gcd a b)
    y*C^2*(W x y * W (x+1) (y+1) * W (x+2) (y+2)) < m * (Nat.gcd u w)^2

def Overlap.pred_square : Prop :=
  ∀ {X Y m n : ℕ}, 1 < m → m < n → m^2 = 1+X → n^2 = 1+Y →
    X.primeFactors = Y.primeFactors → ¬ IsSquare (X*Y)

def Overlap.pair : Prop :=
  ∀ {x y k : ℕ}, 0 < x → x < y → (k=1 ∨ k=2) →
    (x*(x+k)).primeFactors = (y*(y+k)).primeFactors → ¬ IsSquare ((x*(x+k))*(y*(y+k)))

def Overlap.positions : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    i < j → j < 3 → ¬ IsSquare ((x+i)*(y+i)*((x+j)*(y+j)))

def Shared.six_nonsquare : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    ¬ IsSquare (x*(x+1)*(x+2)*(y*(y+1)*(y+2)))

def Overlap.residue : Prop :=
  ∀ {x y i j p d b : ℕ}, i < 3 → j < 3 → i ≠ j → p.Prime → 2 < p →
    p ∣ x+i → p ∣ y+i → b^2*d = (x+j)*(y+j) →
    ∃ t : Fin p, t.val^2%p = d%p ∧ d%p ≠ 0

def Overlap.eleven : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
      (x+i).factorization p % 2 ≠ (y+i).factorization p % 2

def Shared.witness : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ y-x ∧ ¬p ∣ C ∧
      (x+i).factorization p % 2 ≠ (y+i).factorization p % 2

def Reduced.shifts : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    let r := b/g
    let s := (b+1)/h
    let L := (P-D)+(D-P)
    Nat.gcd r g = Nat.gcd r (P+D) ∧ Nat.gcd s h = Nat.gcd s L

def Reduced.square_or_separated : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    (a+1).primeFactors = (b+1).primeFactors →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    (b+1=(a+1)^2 ∧ D=1) ∨ 2 ≤ (P-D)+(D-P)

def Reduced.support_iff : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    let r := b/g
    let s := (b+1)/h
    let L := (P-D)+(D-P)
    (a.primeFactors = b.primeFactors ∧ (a+1).primeFactors = (b+1).primeFactors) ↔
    (r.primeFactors.prod id ∣ P+D ∧ s.primeFactors.prod id ∣ L ∧
      u.primeFactors.prod id ∣ r*s-D ∧ v.primeFactors.prod id ∣ r*s+D)

def Reduced.powers : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    ∀ m k : ℕ,
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    let r := b/g
    let s := (b+1)/h
    let L := (P-D)+(D-P)
    (b ∣ m*a^(k+1) ↔ r ∣ m*(P+D)^k) ∧
    (b+1 ∣ m*(a+1)^(k+1) ↔ s ∣ m*L^k) ∧
    (a ∣ m*b^(k+1) ↔ u ∣ m*(r*s-D)^k) ∧
    (a+1 ∣ m*(b+1)^(k+1) ↔ v ∣ m*(r*s+D)^k)

def Reduced.cost : Prop :=
  ∀ {a b m : ℕ}, 0 < a → a < b →
    0 < m → b ∣ m*a^2 → b+1 ∣ m*(a+1)^2 →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    D^2 * ((g / Nat.gcd (b/g) g) * (h / Nat.gcd ((b+1)/h) h)) < m

def Reduced.costs : Prop :=
  ∀ {a b m n : ℕ}, 0 < a → a < b →
    0 < m → 0 < n →
    b ∣ m*a^2 → b+1 ∣ n*(a+1)^2 →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    let L := (P-D)+(D-P)
    0 < L → h*D < m*(P+D) ∧ g*D < n*L

def Reduced.tall : Prop :=
  ∀ {a b m n : ℕ}, 0 < a → a < b →
    0 < m → 0 < n →
    b ∣ m*a^2 → b+1 ∣ n*(a+1)^2 →
    (a+1)^2 < b+1 → Nat.gcd (a+1) (b+1) < 2*m ∧ Nat.gcd a b < n

def Reduced.fresh_bound : Prop :=
  ∀ {a b m : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    0 < m → b ∣ m*a^2 → b+1 ∣ m*(a+1)^2 →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    let t := min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    m ≤ t^2 * P.primeFactors.prod id → (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) < t

def Reduced.pressure : Prop :=
  ∀ {a b m z k : ℕ}, 0 < a → a < b →
    0 < m → b ∣ m*a^2 → b+1 ∣ m*(a+1)^2 →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let D := (b-a)/(g*h)
    z ∣ D → z ∣ (b*(b+1))^k →
    ((∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) * z)^2 *
      (b.primeFactors.prod id * (b+1).primeFactors.prod id) <
      m * ((b/g).primeFactors.prod id * ((b+1)/h).primeFactors.prod id)

def Reduced.left_fresh : Prop :=
  ∀ {a b m L : ℕ}, 0 < a → a < b →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    0 < m → b ∣ m*a^2 → m < h → m*P ≤ u+(h-m)*L →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤ L

def Reduced.right_fresh : Prop :=
  ∀ {a b n L : ℕ}, 0 < a → a < b →
    let g := Nat.gcd a b
    let h := Nat.gcd (a+1) (b+1)
    let u := a/g
    let v := (a+1)/h
    let P := u*v
    0 < L → (a+1).primeFactors = (b+1).primeFactors →
    0 < n → b+1 ∣ n*(a+1)^2 → n ≤ g → n*P ≤ v+(g+n)*L →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤ L

def Shared.both_identity : Prop :=
  ∀ {x y : ℕ}, 0 < x →
    let g := fun a b : ℕ => Nat.gcd a b
    let h := fun a b : ℕ => b / g a b
    let U := fun a b : ℕ => Nat.gcd (h a b) (g a b)
    let t := fun a b : ℕ => h a b / U a b
    let M := fun a b : ℕ => t a b * t (a+1) (b+1) * t (a+2) (b+2)
    let V := fun a b : ℕ => g a b / (U a b * U b a)
    let W := V x y * V (x+1) (y+1) * V (x+2) (y+2)
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let H := Nat.gcd u w
    x*(x+1)*(x+2)*(y*(y+1)*(y+2)) * C^3 * W = M x y * M y x * (H*(y-x))^3

def Shared.total_coprime : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x%4 = y%4 →
    let g := fun a b : ℕ => Nat.gcd a b
    let h := fun a b : ℕ => b / g a b
    let U := fun a b : ℕ => Nat.gcd (h a b) (g a b)
    let t := fun a b : ℕ => h a b / U a b
    let M := fun a b : ℕ => t a b * t (a+1) (b+1) * t (a+2) (b+2)
    Nat.Coprime (M x y) (M y x)

def Shared.both_bound : Prop :=
  ∀ {x y m n : ℕ}, 0 < x → x < y → 0 < m → 0 < n →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ i < 3, y+i ∣ m*(x+i)^2) → (∀ i < 3, x+i ∣ n*(y+i)^2) →
    let g := fun a b : ℕ => Nat.gcd a b
    let h := fun a b : ℕ => b / g a b
    let U := fun a b : ℕ => Nat.gcd (h a b) (g a b)
    let V := fun a b : ℕ => g a b / (U a b * U b a)
    let W := V x y * V (x+1) (y+1) * V (x+2) (y+2)
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let H := Nat.gcd u w
    x*(x+1)*(x+2) * C^3 * W < m*n * H^3

def Shared.shared_bound : Prop :=
  ∀ {x y m : ℕ}, 0 < x → x < y → 0 < m →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x%4 = y%4 →
    (∀ i < 3, y+i ∣ m*(x+i)^2) → (∀ i < 3, x+i ∣ m*(y+i)^2) →
    let g := fun a b : ℕ => Nat.gcd a b
    let h := fun a b : ℕ => b / g a b
    let U := fun a b : ℕ => Nat.gcd (h a b) (g a b)
    let V := fun a b : ℕ => g a b / (U a b * U b a)
    let W := V x y * V (x+1) (y+1) * V (x+2) (y+2)
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let H := Nat.gcd u w
    x*(x+1)*(x+2) * C^3 * W < m * H^3

def Overlap.split_two : Prop :=
  ∀ {x y i b : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    i < 3 → b^2*2 = (x+i)*(y+i) →
    ∀ {j p : ℕ}, j < 3 → j ≠ i → p.Prime → 2 < p → p ∣ x+j → p%8=1 ∨ p%8=7

def Overlap.two_constraint : Prop :=
  ∀ {x y i b : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    i < 3 → b^2*2 = (x+i)*(y+i) →
    6 ∣ x+i ∧ (i=1 → 120 ∣ x+i) ∧ (i≠1 → 16 ∣ x+i ∨ ¬4 ∣ x+i)

def Reduced.upper_test : Prop :=
  ∀ {a b m n : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (m ≠ 0 ∨ n ≠ 0) →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let A := (a+1)^m
    let B := (b+1)^n
    let U := A / Nat.gcd A B
    let V := B / Nat.gcd A B
    let W := U-V+(V-U)
    (if m%2=n%2 then W ≤ a.gcd b * R b else U+V ≤ R b) →
    F.gcd (b+2) ≤ R b

def Reduced.lower_test : Prop :=
  ∀ {a b m n : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (m ≠ 0 ∨ n ≠ 0) →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let A := a^m
    let B := b^n
    let U := A / Nat.gcd A B
    let V := B / Nat.gcd A B
    let W := U-V+(V-U)
    W ≤ R (b+1)*(if m%2=n%2 then (a+1).gcd (b+1) else 1) →
    F.gcd (b-1) ≤ R (b+1)

def Overlap.two_changes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ i < 3, ∀ a : ℕ, a^2*2 ≠ (x+i)*(y+i)) →
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
    (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 ∧
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ p ≠ q ∧
    (x+j).factorization q % 2 ≠ (y+j).factorization q % 2

def Overlap.single : Prop :=
  ∀ {x y p : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ k < 3, ∀ q : ℕ, q.Prime → 2 < q →
       (x+k).factorization q % 2 ≠ (y+k).factorization q % 2 → q = p) →
    p.Prime ∧ ∃ i j k a b c : ℕ, i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a^2=(x+i)*(y+i) ∧ b^2*2=(x+j)*(y+j) ∧ c^2*p=(x+k)*(y+k) ∧
      ((x%8 = y%8 ∧ p%24=1 ∧ 73 ≤ p) ∨ (x%8 ≠ y%8 ∧ k=1 ∧ p%24=7 ∧ 31 ≤ p))

def Overlap.five_gap : Prop :=
  ∀ {x y i : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (i=0 ∨ i=2) → IsSquare ((x+i)*(y+i)) → 5 ∣ y-x

def Overlap.five_alternative : Prop :=
  ∀ {x y p : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ k < 3, ∀ q : ℕ, q.Prime → 2 < q →
       (x+k).factorization q % 2 ≠ (y+k).factorization q % 2 → q = p) →
    (x%8 = y%8 ∧ ¬5 ∣ y-x ∧ IsSquare ((x+1)*(y+1))) ∨
    (5 ∣ y-x ∧ (p%5=1 ∨ p%5=4) ∧ (x%8=y%8 → 241 ≤ p) ∧
      ∃ j < 3, 30 ∣ x+j ∧ 30 ∣ y+j ∧ ∃ b : ℕ, b^2*2=(x+j)*(y+j))

def Overlap.common_split : Prop :=
  ∀ {x y i b d : ℕ}, 0 < x → x < y → i < 3 → b^2*d = (x+i)*(y+i) → Squarefree d →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    d.Coprime C ∧ ∃ t : ℕ, t^2 % C = d % C

def Overlap.common_changes : Prop :=
  ∀ {x y m : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    m ∣ C → (m%8 ≠ 1 ∧ m%8 ≠ 7) →
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
    (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 ∧
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ p ≠ q ∧
    (x+j).factorization q % 2 ≠ (y+j).factorization q % 2

def Overlap.single_common : Prop :=
  ∀ {x y p : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (∀ k < 3, ∀ q : ℕ, q.Prime → 2 < q →
       (x+k).factorization q % 2 ≠ (y+k).factorization q % 2 → q = p) →
    let u := Nat.gcd x y
    let v := Nat.gcd (x+1) (y+1)
    let w := Nat.gcd (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    (∀ m : ℕ, m ∣ C → m%8=1 ∨ m%8=7) ∧ p.Coprime C ∧
      ∃ t : ℕ, t^2 % C = p % C

def Reduced.upper_minors : Prop :=
  ∀ {a b p : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let X := a+1
    let Y := b+1
    let m := Y.factorization p / Nat.gcd (Y.factorization p) (X.factorization p)
    let n := X.factorization p / Nat.gcd (X.factorization p) (Y.factorization p)
    let D := fun q : ℕ => (m * X.factorization q - n * Y.factorization q) +
      (n * Y.factorization q - m * X.factorization q)
    let V := ∏ q ∈ X.primeFactors.erase p, q ^ D q
    let k := if m%2=n%2 then (1:ℕ) else 2
    R b < F.gcd (b+2) → p ∈ X.primeFactors → a.gcd b * R b + 1 < V^k

def Reduced.lower_minors : Prop :=
  ∀ {a b p : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let X := a
    let Y := b
    let m := Y.factorization p / Nat.gcd (Y.factorization p) (X.factorization p)
    let n := X.factorization p / Nat.gcd (X.factorization p) (Y.factorization p)
    let D := fun q : ℕ => (m * X.factorization q - n * Y.factorization q) +
      (n * Y.factorization q - m * X.factorization q)
    let V := ∏ q ∈ X.primeFactors.erase p, q ^ D q
    let k := if m%2=n%2 then (1:ℕ) else 2
    R (b+1) < F.gcd (b-1) → p ∈ X.primeFactors → R (b+1) * (a+1).gcd (b+1) + 1 < V^k

def Reduced.volume_eq : Prop :=
  ∀ {X Y p : ℕ}, 0 < X → 0 < Y → X.primeFactors = Y.primeFactors → p ∈ X.primeFactors →
    let m := Y.factorization p / Nat.gcd (Y.factorization p) (X.factorization p)
    let n := X.factorization p / Nat.gcd (X.factorization p) (Y.factorization p)
    let D := fun q : ℕ => (m * X.factorization q - n * Y.factorization q) +
      (n * Y.factorization q - m * X.factorization q)
    let g := Nat.gcd (X^m) (Y^n)
    (∏ q ∈ X.primeFactors.erase p, q ^ D q) = (X^m/g) * (Y^n/g)

def Shared.centre_ne : Prop :=
  ∀ {x y m n : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (m ≠ 0 ∨ n ≠ 0) → (x+1)^m ≠ (y+1)^n

def Shared.centre_minor : Prop :=
  ∀ {x y p q : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    p ≠ q → (x+1).primeFactors = {p,q} →
    let X := x+1
    let Y := y+1
    let m := Y.factorization p / Nat.gcd (Y.factorization p) (X.factorization p)
    let n := X.factorization p / Nat.gcd (X.factorization p) (Y.factorization p)
    let D := fun q : ℕ => (m * X.factorization q - n * Y.factorization q) +
      (n * Y.factorization q - m * X.factorization q)
    let d := D q
    0 < d ∧ x.gcd y ∣ q^d-1 ∧
      (x+2).gcd (y+2) ∣ (if m%2=n%2 then q^d-1 else q^d+1)

def Shared.even_centre : Prop :=
  ∀ {x y p : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    p ≠ 2 → (x+1).primeFactors = {p,2} →
    let X := x+1
    let Y := y+1
    let m := Y.factorization p / Nat.gcd (Y.factorization p) (X.factorization p)
    let n := X.factorization p / Nat.gcd (X.factorization p) (Y.factorization p)
    let D := fun q : ℕ => (m * X.factorization q - n * Y.factorization q) +
      (n * Y.factorization q - m * X.factorization q)
    let k := (if m%2=n%2 then (1:ℕ) else 2) * D 2
    x.gcd y * (x+2).gcd (y+2) ∣ 2^k-1 ∧
      4 ≤ (2^k-1 : ℕ).primeFactors.card ∧ 12 ≤ k

def Reduced.upper_double : Prop :=
  ∀ {a b : ℕ}, a < b → ∀ m n : ℕ,
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let L := fun x y t : ℕ => x^(t+1) / Nat.gcd (x^(t+1)) (y^t)
    let H := fun x y t : ℕ => y^t / Nat.gcd (x^(t+1)) (y^t)
    F.gcd (b+2) ∣ (L a b m + 2*H a b m).gcd
      (L (a+1) (b+1) n + H (a+1) (b+1) n)

def Reduced.lower_double : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → ∀ m n : ℕ,
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let L := fun x y t : ℕ => x^(t+1) / Nat.gcd (x^(t+1)) (y^t)
    let H := fun x y t : ℕ => y^t / Nat.gcd (x^(t+1)) (y^t)
    let dist := fun U V : ℕ => U-V+(V-U)
    F.gcd (b-1) ∣ (dist (L a b m) (H a b m)).gcd
      (dist (L (a+1) (b+1) n) (2*H (a+1) (b+1) n))

def Reduced.upper_square : Prop :=
  ∀ {a b : ℕ}, a < b → ∀ n k : ℕ,
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    (F.gcd (b+2))^2 ∣ ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z).natAbs

def Reduced.lower_square : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → ∀ n k : ℕ,
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    (F.gcd (b-1))^2 ∣ ((w:ℤ)*v - 2^k*u*z - 2^k*z*v).natAbs

def Reduced.lower_negative : Prop :=
  ∀ {a b n k : ℕ}, 1 < a → a < b → 0 < n+k →
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    ((w:ℤ)*v - 2^k*u*z - 2^k*z*v) < 0

def Reduced.lower_size : Prop :=
  ∀ {a b n k : ℕ}, 1 < a → a < b → 0 < n+k →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    ((w:ℤ)*v - 2^k*u*z - 2^k*z*v).natAbs ≤ R (b+1)^2 → F.gcd (b-1) ≤ R (b+1)

def Reduced.upper_zero_eq : Prop :=
  ∀ {a b n k : ℕ}, 1 < a → a < b → 0 < n+k →
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z) = 0 → a^m = b^n

def Reduced.upper_size : Prop :=
  ∀ {a b n k : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    0 < n+k →
    let F := ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p
    let R := fun z : ℕ => ∏ p ∈ z.primeFactors.erase 2, p
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z).natAbs ≤ R b^2 → F.gcd (b+2) ≤ R b

def Shared.oddGcd_ne : Prop :=
  ∀ {x y : ℕ}, 0 < x → 2 < y →
    x.primeFactors = y.primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    let G := fun a b : ℕ => Nat.gcd a b / 2^(Nat.gcd a b).factorization 2
    G x y ≠ G (x+2) (y+2)

def Shared.exterior_squares : Prop :=
  ∀ {x y : ℕ}, 0 < x → ∀ n k : ℕ,
    let G := fun a b : ℕ => Nat.gcd a b / 2^(Nat.gcd a b).factorization 2
    let forms := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    G (x+2) (y+2)^2 ∣ (forms x y n k).1.natAbs ∧
    G x y ^ 2 ∣ (forms (x+1) (y+1) n k).2.natAbs

def Shared.all_sizes : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let G := fun a b : ℕ => Nat.gcd a b / 2^(Nat.gcd a b).factorization 2
    let forms := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (∀ n k : ℕ, 0 < n+k → G x y ^ 2 < (forms x y n k).1.natAbs) ∨
    (∀ n k : ℕ, 0 < n+k → G (x+2) (y+2)^2 < (forms (x+1) (y+1) n k).2.natAbs)

def Shared.sizes_sufficient : Prop :=
    let G := fun a b : ℕ => Nat.gcd a b / 2^(Nat.gcd a b).factorization 2
    let forms := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      (∃ n k : ℕ, 0 < n+k ∧ (forms a b n k).1.natAbs ≤ G a b ^ 2) ∧
      (∃ n k : ℕ, 0 < n+k ∧ (forms a b n k).2.natAbs ≤ G (a+1) (b+1)^2)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def Reduced.first_forms : Prop :=
  ∀ a b : ℕ,
    let n := (1:ℕ)
    let k := (0:ℕ)
    let m := n + (k+1)
    let g := Nat.gcd (a^m) (b^n)
    let h := Nat.gcd ((a+1)^m) ((b+1)^n)
    let u := a^m/g
    let v := b^n/g
    let w := (a+1)^m/h
    let z := (b+1)^n/h
    let P := (u:ℤ)*z - 2^k*w*v + (-2)^k*v*z
    let Q := (w:ℤ)*v - 2^k*u*z - 2^k*z*v
    Q = -P ∧ ((a^2).gcd b : ℤ) * ((a+1)^2).gcd (b+1) * P = ((b:ℤ)-a)^2

def Reduced.first_exact : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    let g := a.gcd b
    let h := (a+1).gcd (b+1)
    let D := (b-a)/(g*h)
    S a b = D^2 * (g / Nat.gcd (b/g) g * (h / Nat.gcd ((b+1)/h) h))

def Shared.exact_middle : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let g := fun a b : ℕ => a.gcd b
    let W := fun a b : ℕ => g a b / Nat.gcd (b / g a b) (g a b)
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    C = 1 → 1 < W (x+1) (y+1)

def Shared.first_product : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    let g := fun a b : ℕ => a.gcd b
    let W := fun a b : ℕ => g a b / Nat.gcd (b / g a b) (g a b)
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    S x y * S (x+1) (y+1) * (u.gcd w)^4 =
      (u*w)^2 * (C^4 * W (x+1) (y+1)^2 * (W x y * W (x+2) (y+2)))

def Shared.first_bound : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    9 * (x.gcd y * (x+2).gcd (y+2))^2 ≤ 8 * S x y * S (x+1) (y+1)

def Shared.first_obstruction : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    18 * (x.gcd y)^2 < 17 * S x y ∨ 18 * ((x+2).gcd (y+2))^2 < 17 * S (x+1) (y+1)

def Shared.first_sufficient : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      17*(b-a)^2 ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 *
        (a^2).gcd b * ((a+1)^2).gcd (b+1)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def Reduced.classical_value : Prop :=
  ∀ {a b t : ℕ}, 0 < a → a < b → b+1 = (a+1)^2 → a+2 = 2^t →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    let G := fun a b : ℕ => a.gcd b / 2^(a.gcd b).factorization 2
    S a b = a/2 ∧ G a b = a/2 ∧ G (a+1) (b+1) = a+1

def Reduced.dependent_size : Prop :=
  ∀ {a b i m n : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    i < 2 → (m ≠ 0 ∨ n ≠ 0) → (a+i)^m = (b+i)^n →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let G := fun a b : ℕ => a.gcd b / 2^(a.gcd b).factorization 2
    (form a b 1 0).1.natAbs ≤ G a b ^ 2 ∧ (form a b 1 0).2.natAbs ≤ G (a+1) (b+1)^2

def Reduced.size_power : Prop :=
  ∀ {a b i j n : ℕ}, 0 < a → a < b → 0 < n → 2*i ≤ n → 2*j ≤ n →
    b^i ∣ a^n → (b+1)^j ∣ (a+1)^n →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    S a b ^ n < b^(2*(n-i-j))

def Reduced.size_weighted : Prop :=
  ∀ {a b i j n : ℕ}, 0 < a → a < b → 0 < n → 2*i ≤ n → 2*j ≤ n →
    b^i ∣ a^n → (b+1)^j ∣ (a+1)^n →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let S := fun a b : ℕ => (form a b 1 0).1.natAbs
    (n ≤ 2*i+j → S a b < (a.gcd b)^2) ∧
    (n ≤ i+2*j → S a b < ((a+1).gcd (b+1))^2)

def Shared.middle_height : Prop :=
  ∀ {x y M : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    0 < M → (x+1)^2 ∣ (y+1)*M →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    x+1 < C^2 * M^3

def Shared.middle_square : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (x+1)^2 ∣ y+1 →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    x+1 < C^2

def Reduced.Orders.lower_strict : Prop :=
  ∀ {a b : ℕ}, a < b → 0 < a →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    StrictMono (fun n => (form a b n 0).2.natAbs)

def Reduced.Orders.upper_strict : Prop :=
  ∀ {a b : ℕ}, a < b → 0 < a →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    StrictMono (fun n => (form a b n 0).1.natAbs)

def Reduced.Orders.lower_search : Prop :=
  ∀ {a b : ℕ}, 4 ≤ a → a < b → ∀ T : ℕ,
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    let den := fun a b n k : ℕ => b^n / Nat.gcd (a^(n+(k+1))) (b^n)
    (∃ n k, 0 < n+k ∧ (form a b n k).2.natAbs ≤ T) ↔
      (form a b 1 0).2.natAbs ≤ T ∨
      ∃ n k, 0 < k ∧ 2^k ≤ T+1 ∧ n ≤ k ∧
        den a b n k * den (a+1) (b+1) n k < den a b 1 0 * den (a+1) (b+1) 1 0 ∧
        (form a b n k).2.natAbs ≤ T

def Reduced.Orders.upper_search : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → 2 ∣ a → b.factorization 2 ≤ a.factorization 2 → ∀ T : ℕ,
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (∃ n k, 0 < n+k ∧ (form a b n k).1.natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ 2^k ≤ T ∧
        n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) ∧
        (form a b n k).1.natAbs ≤ T

def Reduced.Orders.upper_n : Prop :=
  ∀ {a b n k T : ℕ}, a < b →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (form a b n k).1.natAbs ≤ T → n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1))

def Reduced.Orders.upper_spacing : Prop :=
  ∀ {a b n k m j T : ℕ}, 0 < a → a < b →
    (a+1)^(n+(k+1)) ≠ (b+1)^n → (a+1)^(m+(j+1)) ≠ (b+1)^m →
    let form := fun a b n k : ℕ =>
      let m := n + (k+1)
      let g := Nat.gcd (a^m) (b^n)
      let h := Nat.gcd ((a+1)^m) ((b+1)^n)
      let u := a^m/g
      let v := b^n/g
      let w := (a+1)^m/h
      let z := (b+1)^n/h
      ((u:ℤ)*z - 2^k*w*v + (-2)^k*v*z, (w:ℤ)*v - 2^k*u*z - 2^k*z*v)
    (form a b n k).1.natAbs ≤ T → (form a b m j).1.natAbs ≤ T →
    4*(T+1) ≤ 2^k → k < j →
    n < m ∧ 2^k * (b-a) < 2*(j+1)*(b+1)

def Descent.upper_lattice : Prop :=
  ∀ {a b U V : ℕ}, 0 < a → a < b →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let A := Nat.gcd ((b+1) / g (a+1) (b+1)) ((g (a+1) (b+1))^2)
    let B := Nat.gcd (b / g a b) (g a b)
    let P := a / g a b * ((a+1) / g (a+1) (b+1))
    let L := U*D
    let R := P*(a+2)*V
    (U % A = V % A ∧ B ∣ U+2*V) → L ≠ R →
    L-R+(R-L) < (G a b + 2)*(A*B) → G (a+2) (b+2) ≤ G a b

def Descent.lower_lattice : Prop :=
  ∀ {a b U V : ℕ}, 1 < a → a < b →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let A := Nat.gcd (b / g a b) ((g a b)^2)
    let B := Nat.gcd ((b+1) / g (a+1) (b+1)) (g (a+1) (b+1))
    let P := a / g a b * ((a+1) / g (a+1) (b+1))
    let L := U*D
    let R := P*(a-1)*V
    (U % A = V % A ∧ B ∣ U+2*V) → L ≠ R →
    L-R+(R-L) < (G (a+1) (b+1) + 2)*(A*B) → G (a-1) (b-1) ≤ G (a+1) (b+1)

def Descent.odd_failure : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 → Odd a →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    G a b < G (a+2) (b+2) →
    ∃ E : ℕ, D = (a+2)*E ∧ 10 ≤ E ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a+1 ∧ p^2 ∣ E-1

def Descent.prime_power_test : Prop :=
  ∀ {a b p j : ℕ}, 1 < a → a < b → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 → Odd a → p.Prime → j ≠ 2*(a+1).factorization p →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    D = (a+2)*(1+p^j) → G (a+2) (b+2) ≤ G a b

def Reduced.Orders.upper_exception : Prop :=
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
    4*(T+1) ≤ 2^k → 2*((a+1).log2+2) ≤ k →
    let L := (a+1).log2+1
    let A := L * ((a+2)*(1+2*L)+2)
    ∃ d Z W : ℕ, 0 < d ∧ 0 < Z ∧ d+Z=W ∧ d.Coprime Z ∧ 2^k < 2*W ∧
      ((d*Z*W).primeFactors.prod id)^(2*A) < W^(2*A-1)

def Reduced.Orders.lower_size_iff : Prop :=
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
    let T := G (a+1) (b+1)^2
    (∃ n k, 0 < n+k ∧ (form a b n k).2.natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ k ≤ (T+1).log2 ∧ n ≤ max 1 k ∧ (form a b n k).2.natAbs ≤ T

def Shared.allowance_bound : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    A (x+1) (y+1) ≤ C^2

def Shared.allowance_obstruction : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    c y * (x.gcd y)^2 * A (x+1) (y+1) < 17 * D x y ^ 2 ∨
      c (y+2) * ((x+2).gcd (y+2))^2 * A (x+1) (y+1) < 17 * D (x+1) (y+1) ^ 2

def Shared.allowance_sufficient : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
      let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
      let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
      17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
        (c (b+1) * ((a+1).gcd (b+1))^2 * A a b)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def Shared.first_implies_allowance : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → 6 ∣ b-a →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    17*(b-a)^2 ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 *
      (a^2).gcd b * ((a+1)^2).gcd (b+1) →
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * A a b)

def Shared.allowance_failure : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → 6 ∣ b-a →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    min (c b * (a.gcd b)^2 * A (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * A a b) < 17 * D a b ^ 2 →
    min (a.gcd b) ((a+1).gcd (b+1)) < 3*D a b ∧
    (∀ i < 2, ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → (a+i)^m ≠ (b+i)^n) ∧
    ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4)

def Shared.residual_dvd : Prop :=
  ∀ {x y : ℕ}, x < y →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    R (x+1) (y+1) ∣ C ∧ C ∣ u.gcd w * R (x+1) (y+1)

def Shared.residual_cases : Prop :=
  ∀ {x y : ℕ}, x < y →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    C = R (x+1) (y+1) ∨ C = 2*R (x+1) (y+1)

def Shared.refined_bound : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    let B := fun u v : ℕ =>
      if A u v ≤ (R u v)^2 then (R u v)^2 else max (A u v) (4*(R u v)^2)
    B (x+1) (y+1) ≤ C^2 ∧ C^2 ≤ 4*B (x+1) (y+1)

def Shared.refined_obstruction : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    let B := fun u v : ℕ =>
      if A u v ≤ (R u v)^2 then (R u v)^2 else max (A u v) (4*(R u v)^2)
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    c y * (x.gcd y)^2 * B (x+1) (y+1) < 17 * D x y ^ 2 ∨
      c (y+2) * ((x+2).gcd (y+2))^2 * B (x+1) (y+1) < 17 * D (x+1) (y+1) ^ 2

def Shared.refine_test : Prop :=
  ∀ {a b : ℕ},
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    let B := fun u v : ℕ =>
      if A u v ≤ (R u v)^2 then (R u v)^2 else max (A u v) (4*(R u v)^2)
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * A (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * A a b) →
    17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * B (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * B a b)

def Shared.commonGap_exact : Prop :=
  ∀ {x y : ℕ}, x < y →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let X := x+1
    C = (y+1-X) / Nat.gcd (y+1-X) ((X^3-X) / Nat.gcd (X-1) 2)

def Shared.stable_two_iff : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    2 ∣ C ↔ ∀ i < 3, (x+i).factorization 2 = (y+i).factorization 2

def Shared.commonGap_double_stable : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    let g := fun a b : ℕ => a.gcd b
    let u := g x y
    let v := g (x+1) (y+1)
    let w := g (x+2) (y+2)
    let C := Nat.gcd ((y-x)/(u*v)) (((y+1)-(x+1))/(v*w))
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    C = 2*R (x+1) (y+1) ↔
      2 ∣ x ∧ x.factorization 2 = y.factorization 2 ∧
        (x+2).factorization 2 = (y+2).factorization 2

def Shared.residual_height_except : Prop :=
  ∀ {X Y M : ℕ}, 1 < X → X < Y → ¬ (Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5) →
    0 < M → X^2 ∣ Y*M → X < ((Y-X)/Nat.gcd (Y-X) (X^3-X))^2 * M^3

def Shared.allowance_gt_residual_iff : Prop :=
  ∀ {X Y : ℕ}, 1 < X → X < Y →
    let A := 1 + X / (X^2 / Nat.gcd (X^2) Y)^3
    let R := (Y-X)/Nat.gcd (Y-X) (X^3-X)
    R^2 < A ↔ Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5

def Shared.refined_gt_residual_iff : Prop :=
  ∀ {X Y : ℕ}, 1 < X → X < Y →
    let A := 1 + X / (X^2 / Nat.gcd (X^2) Y)^3
    let R := (Y-X)/Nat.gcd (Y-X) (X^3-X)
    R^2 < (if A ≤ R^2 then R^2 else max A (4*R^2)) ↔ Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5

def Shared.score_obstruction : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S x y < S (x+2) (y+2) ∨ S (x+2) (y+2) < S x y

def Shared.score_sufficient : Prop :=
  (∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S (a+2) (b+2) ≤ S a b ∧ S (a-1) (b-1) ≤ S (a+1) (b+1)) →
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def Shared.score_of_refined : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    let c := fun z : ℕ => if 2 ∣ z then if 4 ∣ z then 6 else 3 else 17
    let A := fun u v : ℕ => 1 + u / (u^2 / Nat.gcd (u^2) v)^3
    let R := fun u v : ℕ => (v-u)/Nat.gcd (v-u) (u^3-u)
    let B := fun u v : ℕ =>
      if A u v ≤ (R u v)^2 then (R u v)^2 else max (A u v) (4*(R u v)^2)
    let D := fun u v : ℕ => (v-u)/(u.gcd v * (u+1).gcd (v+1))
    17 * D a b ^ 2 ≤ min (c b * (a.gcd b)^2 * B (a+1) (b+1))
      (c (b+1) * ((a+1).gcd (b+1))^2 * B a b) →
    S (a+2) (b+2) ≤ S a b ∧ S (a-1) (b-1) ≤ S (a+1) (b+1)

def Descent.odd_gap_ne : Prop :=
  ∀ {a b p j : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 → Odd a → p.Prime →
    (b-a)/(a.gcd b * (a+1).gcd (b+1)) ≠ (a+2)*(1+p^j)

def Descent.odd_plural : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 → Odd a →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    G a b < G (a+2) (b+2) →
    ∃ E p q : ℕ, D = (a+2)*E ∧ 13 ≤ E ∧
      p.Prime ∧ p ∣ a+1 ∧ q.Prime ∧ p ≠ q ∧ p^2*q ∣ E-1

def Descent.upper_jump : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let P := a / g a b * ((a+1) / g (a+1) (b+1))
    let f := a+2
    let H := G f (b+2)
    let W := P*(f / H)
    let E := D/H
    let X := a+1
    let Y := b+1
    1 < D →
    ∃ p : ℕ, p.Prime ∧ p ∣ X ∧ 4*X.factorization p < Y.factorization p ∧
      (W-E+(E-W)).factorization p = 2*X.factorization p

def Descent.lower_jump : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a+1 ∣ b+1 →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let P := a / g a b * ((a+1) / g (a+1) (b+1))
    let f := a-1
    let H := G f (b-1)
    let W := P*(f / H)
    let E := D/H
    let X := a
    let Y := b
    1 < D →
    ∃ p : ℕ, p.Prime ∧ p ∣ X ∧ 4*X.factorization p < Y.factorization p ∧
      (W-E+(E-W)).factorization p = 2*X.factorization p

def Descent.upper_comparison : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let z := a
    let f := a+2
    ((¬8 ∣ z ∧ D < 19*f) ∨ (¬16 ∣ z ∧ 6*D < 31*f)) →
    G f (b+2) ≤ G a b

def Descent.lower_comparison : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 →
    let g := fun a b : ℕ => a.gcd b
    let G := fun a b : ℕ => g a b / 2^(g a b).factorization 2
    let D := (b-a)/(g a b * g (a+1) (b+1))
    let z := a+1
    let f := a-1
    ((¬8 ∣ z ∧ D < 19*f) ∨ (¬16 ∣ z ∧ 6*D < 31*f)) →
    G f (b-1) ≤ G (a+1) (b+1)

def Shared.score_up_iff : Prop :=
  ∀ {a b : ℕ}, 1 < a → a ∣ b →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S a b < S (a+2) (b+2) ↔ a+2 ∣ b+2 ∧ (4 ∣ b → a ≤ 10)

def Shared.score_up_match_iff : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S a b < S (a+2) (b+2) ↔ a+2 ∣ b+2 ∧ ¬4 ∣ b

def Shared.score_down_iff : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → a+1 ∣ b+1 →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S (a+1) (b+1) < S (a-1) (b-1) ↔ a-1 ∣ b-1 ∧ 4 ∣ b-1 ∧ 12 ≤ a

def Shared.score_down_even_iff : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → 2 ∣ b-a → a+1 ∣ b+1 →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    S (a+1) (b+1) < S (a-1) (b-1) ↔ a-1 ∣ b-1 ∧ 4 ∣ a-1 ∧ 4 ∣ b-1 ∧ 13 ≤ a

def Shared.endpoint_support : Prop :=
  ∀ {x y s U W : ℕ}, 0 < x → x < y →
    y.primeFactors ⊆ x.primeFactors → (y+2).primeFactors ⊆ (x+2).primeFactors →
    y = x*U → y+2 = (x+2)*W →
    2*(y-x) = x*(x+1)*(x+2)*s →
    1 < U ∧ 1 < W ∧ U.Coprime W ∧
    ∀ p : ℕ, p.Prime → p ∣ U*W → p ∣ s+1 ∧ ¬p ∣ x+1

def Shared.square_score_gap : Prop :=
  ∀ {x y s u v : ℕ}, 0 < x → x < y → 9 ≤ s →
    2*(y-x) = x*(x+1)*(x+2)*s → y = x*u^2 → y+2 = (x+2)*v^2 → (x+1)^2 < s

def Shared.dividing_gap : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 218 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Shared.gap_candidate : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    let K := fun s N d : ℕ => Squarefree d ∧ d ∣ N ∧ ∃ z : ℕ, (2*d*z^2)%s = 2%s
    ∃ s : ℕ, 218 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
      (∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
        q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ (2*d*z^2)%(s*(x+1)*q) = 2%(s*(x+1)*q)) ∧
      (∃ a b c : ℕ, K s (s+1) a ∧ K s (s-2) b ∧
        K s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1) ∧
      ¬(∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2)

def Shared.score_failure : Prop :=
  ∀ {a b : ℕ}, 1 < a → a < b → 6 ∣ b-a →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    let S := fun u v : ℕ => (if 4 ∣ v then 2 else 1) * (u.gcd v)^4
    let D := (b-a)/(a.gcd b * (a+1).gcd (b+1))
    ¬(S (a+2) (b+2) ≤ S a b ∧ S (a-1) (b-1) ≤ S (a+1) (b+1)) →
    4 ≤ D ∧ (min (a.gcd b) ((a+1).gcd (b+1)))^4 < 32*D^4 ∧
    b+1 ≠ (a+1)^2 ∧ ¬(b ∣ a^3 ∧ b+1 ∣ (a+1)^3) ∧
    (a ∣ b → ¬ b+1 ∣ (a+1)^4) ∧ (a+1 ∣ b+1 → ¬ b ∣ a^4)

def Shared.endpoint_no_squares : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    ¬(∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2)

def Shared.endpoint_residue_prime : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s →
    ∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ (2*d*z^2)%(s*(x+1)*q) = 2%(s*(x+1)*q)

def Shared.multiplier_classes : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2 < s → 2*(y-x) = x*(x+1)*(x+2)*s →
    let K := fun s N d : ℕ => Squarefree d ∧ d ∣ N ∧ ∃ z : ℕ, (2*d*z^2)%s = 2%s
    ∃ a b c : ℕ, K s (s+1) a ∧ K s (s-2) b ∧ K s (s+1) c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1

def Shared.dividing_gap_101 : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 101 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Dividing.center_seven : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ¬ y+1 ∣ (x+1)^7

def Dividing.endpoint_five : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ¬ y ∣ x^5 ∧ ¬ y+2 ∣ (x+2)^5

def Shared.multiplier_three : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s →
    3 ≤ (s+1).primeFactors.card

def Shared.common_power_small : Prop :=
  ∀ {x y s p q k l : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*p^k → y+2=(x+2)*q^l →
    2*(y-x) = x*(x+1)*(x+2)*s →
    s < 8*(x+1)^3 → k.gcd l ≤ 3

def Shared.quotient_independent : Prop :=
  ∀ {x y s U W : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*U → y+2=(x+2)*W →
    2*(y-x) = x*(x+1)*(x+2)*s →
    ∀ {i j k a b c : ℕ}, U^i*W^j*(s+1)^k = U^a*W^b*(s+1)^c → i=a ∧ j=b ∧ k=c

def Shared.centre_residue : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s →
    ∃ p e T A : ℕ, p.Prime ∧ 0 < e ∧ x+1 = p^e*T ∧ ¬p ∣ T ∧
      s = 2 + p^(2*e)*A ∧ A % (p^(4*e+1)) = (s*T^2) % (p^(4*e+1)) ∧
      A % (p^(2*e)) = (2*T^2) % (p^(2*e)) ∧
      (p ≠ 2 → ¬p ∣ A) ∧ (p = 2 → 3 ≤ e ∧ A%16 = 2)

def Shared.centre_square : Prop :=
  ∀ {x y s n : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s →
    s = 2 + n^2 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ x+1 ∧ (p%8 = 1 ∨ p%8 = 7)

def Dividing.endpoint_six : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ¬ y ∣ x^6 ∧ ¬ y+2 ∣ (x+2)^6

def Shared.quotient_four_independent : Prop :=
  ∀ {x y s U V W : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W →
    2*(y-x) = x*(x+1)*(x+2)*s →
    ∀ {i j k l a b c d : ℕ}, U^i*V^j*W^k*(s+1)^l = U^a*V^b*W^c*(s+1)^d →
      i=a ∧ j=b ∧ k=c ∧ l=d

def Shared.centre_rigid : Prop :=
  ∀ {X V m : ℕ}, 0 < m → 0 < X → V+m^2 = (m^2+1)*X^2 →
    (∀ p : ℕ, p.Prime → p ∣ V → p ∣ X) → m ∣ X → (∃ u : ℕ, V=u^2) → V = X^4

def Shared.centre_not_power : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s →
    ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)

def Shared.dividing_gap_531 : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 531 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Shared.even_dependence : Prop :=
  ∀ {X V N : ℕ}, 1 < X → 1 < N → V+N=(N+1)*X^2 →
    ((∃ i j : ℕ, (i ≠ 0 ∨ j ≠ 0) ∧ V^i=N^j) ↔ N=X^2 ∧ V=X^4)

def Shared.even_independent : Prop :=
  ∀ {x y V N : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y+1=(x+1)*V → 1 < N → y-x=x*(x+1)*(x+2)*(N+1) →
    ∀ {i j : ℕ}, i ≠ 0 ∨ j ≠ 0 → V^i ≠ N^j

def Shared.dividing_gap_1129 : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 1129 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Shared.dividing_jumps : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 7 else 6)*(x+i).factorization p < (y+i).factorization p

def Shared.dividing_candidate : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    let K := fun s N d : ℕ => Squarefree d ∧ d ∣ N ∧ ∃ z : ℕ, (2*d*z^2)%s = 2%s
    ∃ s : ℕ, 1154 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
      (∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
        q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ (2*d*z^2)%(s*(x+1)*q) = 2%(s*(x+1)*q)) ∧
      (∃ a b c : ℕ, K s (s+1) a ∧ K s (s-2) b ∧
        K s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1 ∧
        (s%2 = 1 → b%4 = 1) ∧ (∃ z : ℕ, (2*a*z^2)%(x+1) = 2%(x+1)) ∧
        (∃ z : ℕ, (2*c*z^2)%(x+1) = 2%(x+1)) ∧ (∃ z : ℕ, (2*b*z^2)%a = 2%a) ∧
        (∃ z : ℕ, (2*b*z^2)%c = 2%c)) ∧
      (¬∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2) ∧
      3 ≤ (s+1).primeFactors.card ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)) ∧
      ¬ y ∣ x^6 ∧ ¬ y+1 ∣ (x+1)^7 ∧ ¬ y+2 ∣ (x+2)^6

def Shared.dividing_gap_1154 : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 1154 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Shared.cubic_gap : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    577*x*(x+1)*(x+2) ≤ y-x

def Shared.even_orders : Prop :=
  ∀ {x y s a b c : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → 2<s → s%2=1 → c.Prime →
    (∀ p : ℕ, p.Prime → p ∣ s+1 → p=a ∨ p=b ∨ p=c) →
    (∀ p : ℕ, p=a ∨ p=b ∨ p=c → ∀ k : ℕ, (p^k)%s = 1%s → 2 ∣ k) →
    ∃ d z : ℕ, 1<d ∧ Squarefree d ∧ d ∣ s-2 ∧
      (2*d*z^2)%c = 2%c ∧ (2*d*z^2)%8 = 2%8

def Shared.five_independent : Prop :=
  ∀ {x y U V W N : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W →
    1<N → y-x=x*(x+1)*(x+2)*(N+1) →
    let M := N / 3^(N.factorization 3)
    (¬3 ∣ N ∨ M%3 = 2 ∨ (¬IsSquare M ∧ Odd (N.factorization 3))) →
    ∀ {i j k l r a b c d e : ℕ}, U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e →
      i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e

def Shared.dividing_gap_1155 : Prop :=
  ∀ {x y : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ s : ℕ, 1155 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s

def Shared.lift_conditions : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 → 2 < s → 2*(y-x)=x*(x+1)*(x+2)*s →
    let C := fun N d b c : ℕ => Squarefree d ∧ d ∣ N ∧
      ∃ z : ℕ, 0 < z ∧ (∀ p : ℕ, p.Prime → p ∣ z → p ∣ N) ∧
        (2*d*z^2)%(s*b*c) = 2%(s*b*c)
    ∃ a b c : ℕ, C (s+1) a b c ∧ C (s-2) b a c ∧ C (s+1) c a b ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ a ∣ x ∧ b ∣ x+1 ∧ c ∣ x+2

def Cube.separation : Prop :=
  ∀ {A B a b : ℕ}, 0<A → A<B → B≤A+2 → 0<b → b≤a → A*a^3+B=B*b^3+A →
    ∀ {n : ℕ}, 3≤n → A^n*b^2 ≤ 2*12^n*b^3 + 2*(48*B)^n*A^n

def Cube.second_spacing : Prop :=
  ∀ {A B a b : ℕ}, 4≤A → A<B → B≤A+2 → 1<b → A*a^3+B=B*b^3+A → A^3 < 4*b

def Cube.no_pair : Prop :=
  ∀ {A B a b : ℕ}, 1000≤A → A<B → B≤A+2 → 1<b → b≤a → A*a^3+B=B*b^3+A → False

def Powers.spacing : Prop :=
  ∀ {A B a b n : ℕ}, 4≤A → A<B → B≤A+2 → 1<b → 3≤n → Odd n →
    A*a^n+B=B*b^n+A → A^2 < 2*b

def Powers.no_two_cubes : Prop :=
  ∀ {x y i j a b : ℕ}, 1000 ≤ x → x < y → i < j → j < 3 →
    y+i=(x+i)*a^3 → y+j=(x+j)*b^3 → False

def Powers.common_gap : Prop :=
  ∀ {x y i j a b n : ℕ}, 4≤x → x<y →
    (∀ k < 3, (x+k).primeFactors = (y+k).primeFactors) →
    i<j → j<3 → 1<n → y+i=(x+i)*a^n → y+j=(x+j)*b^n →
    x^10 < 128*(y-x) ∧ (1000 ≤ x → x^11 < 64*(y-x))

def Powers.coprime_exponents : Prop :=
  ∀ {x y i j a b m n s : ℕ}, 4≤x → x<y →
    (∀ k < 3, (x+k).primeFactors = (y+k).primeFactors) →
    i<j → j<3 → y+i=(x+i)*a^m → y+j=(x+j)*b^n → 2*(y-x)=x*(x+1)*(x+2)*s →
    (128*s ≤ x^7 ∨ (1000 ≤ x ∧ 64*s ≤ x^8)) → m.Coprime n

def Shared.pell_small : Prop :=
  ∀ {m w T d : ℕ}, d^2+2 ≤ 2*m →
    (w^2+d^2=(m^2+1)*T^2 ∨ w^2=(m^2+1)*T^2+d^2) → d ∣ T ∧ d ∣ w

def Shared.dyadic_exclusion : Prop :=
  ∀ {x y s p k d : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s → p.Prime → (d=2 ∨ d=4) →
    (p%8=5 ∨ (d=2 ∧ p%8=3)) → s ≠ 2*(1+d^2*p^k)

def Shared.balanced_exclusion : Prop :=
  ∀ {x y s p q a b : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x) = x*(x+1)*(x+2)*s → p.Prime → q.Prime → 0<a → 0<b →
    p^a < 2*q^b → q^b < 2*p^a → (p%8=3 ∨ p%8=5) → (q%8=3 ∨ q%8=5) →
    (p*q%5=2 ∨ p*q%5=3) → 5 ∣ 1+(p^a*q^b)^2 → s ≠ 2*(1+(p^a*q^b)^2)

def Shared.five_restrictions : Prop :=
  ∀ {x y U V W N : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W →
    1<N → y-x=x*(x+1)*(x+2)*(N+1) →
    let M := N / 3^(N.factorization 3)
    ∀ {i j k l r a b c d e : ℕ}, U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e →
      (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠3 ∧ q≠3 ∧ p≠q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
         p ∣ N ∧ p ∣ V ∧ ¬q ∣ N ∧ ¬q ∣ V) ∧
        3 ∣ N ∧ (IsSquare M ∨
          (9216 ∣ N ∧ 24 ∣ x+1 ∧ IsSquare V ∧
            ∃ P u v : ℕ, 2 ∣ P ∧ P%3=1 ∧ 0<u ∧ 5≤v ∧ Odd v ∧ 3*u<v ∧
              8 ∣ P^u ∧ V / 3^(V.factorization 3) = (P^u)^2 ∧ M=P^v)))

def Shared.power_residue : Prop :=
  ∀ {x y s n : ℕ}, 1000 ≤ x → x<y →
    (∀ i < 3, (x+i).primeFactors=(y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → 1<n → (n≤3 ∨ 64*s≤x^8) →
    ∃ d z q : ℕ, 1<d ∧ d ∣ (s+1)^(n-1) ∧ (∀ p : ℕ, p.Prime → ¬p^n ∣ d) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ d*z ∧ ¬q ∣ x+1 ∧ d.Coprime (x+1) ∧
      (∀ p : ℕ, p.Prime → p ∣ z → p ∣ s+1) ∧
      (d*z^n)%s = 1%s ∧ (2*d*z^n)%(s*(x+1)*q) = 2%(s*(x+1)*q)

def Shared.dividing_start : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    1000 ≤ x

def Shared.dividing_powers : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∀ {i j a b n : ℕ}, i<j → j<3 → 1<n → y+i=(x+i)*a^n → y+j=(x+j)*b^n →
      Nat.Coprime 6 n ∧ x^11 < 64*(y-x)

def Shared.dividing_exponents : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∀ {i j a b m n : ℕ}, i<j → j<3 → y+i=(x+i)*a^m → y+j=(x+j)*b^n →
      Nat.Coprime 6 (m.gcd n) ∧ (64*(y-x) ≤ x^11 → m.Coprime n)

def Shared.odd_power_neighbor : Prop :=
  ∀ {p j B : ℕ}, p.Prime → p≠2 → 9<p^j →
    (∀ q : ℕ, q.Prime → q ∣ B → q=2) → (p^j+1=B ∨ B+1=p^j) → p^j=p

def Shared.square_center_primes : Prop :=
  ∀ {x y : ℕ}, 9<x → x.primeFactors=y.primeFactors →
    4*(x+1)^2 ≤ y → IsSquare (y+1) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p∣x ∧ q∣x

def Shared.two_prime_center : Prop :=
  ∀ {x y p q r u : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    8 ∣ x → (∀ d : ℕ, d.Prime → d ∣ x → d=2 ∨ d=p) →
    (∀ d : ℕ, d.Prime → d ∣ x+1 → d=q ∨ d=r) →
    (∀ d : ℕ, d.Prime → d ∣ x+2 → d=2 ∨ d=u) →
    q.Prime → r.Prime → u.Prime → u≠2 → q ∣ x+1 → (q%8=3 ∨ q%8=5) → IsSquare (x+1)

def Shared.sparse_start : Prop :=
  ∀ {x y p q r u : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    8 ∣ x → (∀ d : ℕ, d.Prime → d ∣ x → d=2 ∨ d=p) →
    (∀ d : ℕ, d.Prime → d ∣ x+1 → d=q ∨ d=r) →
    (∀ d : ℕ, d.Prime → d ∣ x+2 → d=2 ∨ d=u) →
    q.Prime → r.Prime → u.Prime → u≠2 → q ∣ x+1 → (q%8=3 ∨ q%8=5) → False

def Dividing.center_eight_of_gap : Prop :=
  ∀ {X Y s : ℕ}, 1000≤X → 74≤s → X^5≠Y → X^7≠Y →
    2*Y=2*X+s*(X^2-1)*X → ¬Y ∣ X^8

def Dividing.center_eight : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ¬ y+1 ∣ (x+1)^8

def Dividing.center_nine_of_square : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    (x+1)^2 ∣ y+1 → ¬ y+1 ∣ (x+1)^9

def Dividing.missing_both : Prop :=
  ∀ {X V W h : ℕ}, 0<X → V*W=X^8 → ¬X ∣ V → ¬X ∣ W → V=1+h*(X^2-1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ X ∧ ¬p ∣ V) ∧ (∃ q : ℕ, q.Prime ∧ q ∣ X ∧ ¬q ∣ W)

def Dividing.Nine.height : Prop :=
  ∀ {X V s : ℕ}, 1000≤X → 74≤s → 2*V=2+s*(X^2-1) → V ∣ X^8 → X^4<4*s^3

def Dividing.center_window : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y →
    (∀ i < 3, (x+i).primeFactors=(y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → y+1 ∣ (x+1)^9 →
    (x+1)^4 < 4*s^3 ∧ (x+1)^13 < 33*(y+1)^3 ∧ (y+1)^3 < 33*(x+1)^17

def Shared.center_extremes : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y →
    (∀ i < 3, (x+i).primeFactors=(y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → Even s → y+1 ∣ (x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
      (y+1).factorization p=9*(x+1).factorization p ∧
      (y+1).factorization q=(x+1).factorization q

def Regular.of_small_divisor : Prop :=
  ∀ {x y V U W D : ℕ}, 0<x → 1<V → y=x*U → y+2=(x+2)*W → y+1=(x+1)*V →
    (U*W).gcd (x*(x+2)) ∣ D → 4≤D → D^15<V^2 →
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16)

def Regular.jumps : Prop :=
  ∀ {x y R S s : ℕ}, 1000≤x+1 → x<y → x ∣ y → x+2 ∣ y+2 → 1<R → 1<S →
    R.Coprime S → x+1=R*S → y+1=(x+1)*R^8 → y-x=x*(x+1)*(x+2)*s →
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16)

def Regular.support : Prop :=
  ∀ {x y R S V U W s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → y+2=(x+2)*W → x+1=R*S → y+1=(x+1)*V → V=R^8 → y-x=x*(x+1)*(x+2)*s →
    ∃ t : ℤ, (R:ℤ)^4-S^4=t*((x:ℤ)*((x:ℤ)+2)) ∧
      (U*W).primeFactors.prod id ∣ (U*W).gcd (x*(x+2)) ∧
      (U*W).gcd (x*(x+2)) ∣ (4*t^2-25).natAbs

def Shared.even_split : Prop :=
  ∀ {x y s V B : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → y+1=(x+1)*V → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → Even s →
    (x+1)^9=(y+1)*B →
    (∃ R S : ℕ, 1<R ∧ 1<S ∧ x+1=R*S ∧ R.Coprime S ∧ V=R^8 ∧ B=S^8) ∨
    (8∣x+1 ∧ s%32=2 ∧ ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣B ∧ Z∣(x+1)^2 ∧
      V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ (4*Z-25)^15<V^2 ∧ (4*Z-25)^15<B^2)

def Shared.ninth_endpoints : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → Even s → y+1∣(x+1)^9 →
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16)

def Shared.no_twenty_five : Prop :=
  ∀ {x y s V : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → y+1=(x+1)*V → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s →
    (2*((x:ℤ)+1)^2+2-s)^2≠25*(V:ℤ)

def Dividing.Nine.odd_separation : Prop :=
  ∀ {X A s : ℤ}, 1000≤X → 74≤s → 200≤A → A%2=1 → s%2=1 → s≤2*X^2+2 →
    A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2 → A^7<16384*X^4

def Dividing.Nine.odd_impossible : Prop :=
  ∀ {X V W M s t : ℕ}, 1000≤X → 74≤s → 74≤t → s%2=1 → V*W=X^8 →
    2*V=2+s*(X^2-1) → 2*W=2+t*(X^2-1) →
    M*(X^2-1)+1=V^2*((X^2-1)+1) → M∣(X^2-1)^8 →
    (2*(X:ℤ)^2+2-s)^2≠25*(V:ℤ) → False

def Shared.odd_endpoint_product : Prop :=
  ∀ {x y s U W : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → x+1∣y+1 → y+2=(x+2)*W → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 →
    y+1∣(x+1)^9 → ¬ U*W ∣ (x*(x+2))^8

def Shared.no_three_ninths : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^9 ∧ y+1∣(x+1)^9 ∧ y+2∣(x+2)^9)

def Shared.dividing_jump_nine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∃ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      9*(x+i).factorization p < (y+i).factorization p

def Dividing.Nine.separate_divisor : Prop :=
  ∀ {x y U V W s : ℕ} {A : ℤ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 →
    (2*((x:ℤ)+1)^2+2-s)^2=A*V → 2*(U.gcd x:ℤ)*(W.gcd (x+2):ℤ)∣A-25

def Dividing.Nine.odd_lower : Prop :=
  ∀ {x y s V : ℕ} {A : ℤ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → y+1=(x+1)*V → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 →
    (2*((x:ℤ)+1)^2+2-s)^2=A*V → 129≤A

def Dividing.Nine.fourth_height : Prop :=
  ∀ {X A s : ℤ}, 1000≤X → 74≤s → 129≤A → A%8=1 → s%2=1 → s≤2*X^2+2 →
    A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2 → 210*A^5<32768*X^2

def Dividing.Nine.odd_gcds : Prop :=
  ∀ {x y s U W : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → x+1∣y+1 → y+2=(x+2)*W → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 →
    y+1∣(x+1)^9 → let G := U.gcd x * W.gcd (x+2)
    ((U*W).gcd (x*(x+2)))^15<U*W ∧ G^17<U*W ∧ G^8<U ∧ G^8<W

def Dividing.Nine.odd_endpoints : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    (¬y∣x^9) ∧ (¬y+2∣(x+2)^9) ∧ ¬(y∣x^18 ∧ y+2∣(x+2)^18)

def Regular.fifteenth : Prop :=
  ∀ {R S t : ℕ}, 1<S → 4≤t → R.Coprime S →
    (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2) → t^7<S^2 ∧ t^8<R^2

def Shared.ninth_twenty : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → Even s →
    y+1∣(x+1)^9 → (¬y∣x^10) ∧ (¬y+2∣(x+2)^10) ∧ ¬(y∣x^20 ∧ y+2∣(x+2)^20)

def Shared.ninth_both : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    (¬y∣x^9) ∧ (¬y+2∣(x+2)^9) ∧ ¬(y∣x^18 ∧ y+2∣(x+2)^18)

def Shared.no_mixed_powers : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^18 ∧ y+1∣(x+1)^9 ∧ y+2∣(x+2)^18)

def Shared.dividing_jump_mixed : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∃ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      (if i=1 then 9 else 18)*(x+i).factorization p < (y+i).factorization p

def Dividing.sharp_window : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^9 →
    128*(x+1)^8<s^5 ∧ 4*(x+1)^23<(y+1)^5 ∧ 4*(y+1)^5<(x+1)^27

def Dividing.Tenth.center_window : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^10 →
    (x+1)^16<2^18*s^19 ∧ (x+1)^73<2^37*(y+1)^19 ∧ (y+1)^2<1025*(x+1)^15

def Dividing.Tenth.defect : Prop :=
  ∀ {X V B s : ℕ}, 1000≤X → 1024≤s → 2*V=2+s*(X^2-1) → V*B=X^9 → ¬V∣X^8 →
    let D := X / X.gcd B
    1<D ∧ D∣X ∧ D^9∣V ∧ V∣D*X^8 ∧ D^2∣s-2 ∧ D^8<2*s^3 ∧ X^2≤4*D*(s-2)^2

def Dividing.Tenth.middle_filter : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^10 →
    ¬y+1∣(x+1)^9 → let N := if 2∣s then s/2-1 else s-2
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p ∧
      N.factorization p=2*(x+1).factorization p ∧ p^(4*N.factorization p)<N^3

def Dividing.Tenth.dominant_power : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^10 →
    ¬y+1∣(x+1)^9 → ∀ {p a u : ℕ}, p.Prime → (if 2∣s then s/2-1 else s-2)=p^a*u →
    Squarefree u → p^a<u^3 ∧ (¬p∣u → 0<a ∧ Even a)

def Dividing.Tenth.center_size : Prop :=
  ∀ {X V s p u : ℕ}, 0<X → 0<V → 2≤s → 2*V=2+s*(X^2-1) → V∣X^9 → p.Prime →
    (if 2∣s then s/2-1 else s-2)=p^(2*X.factorization p)*u → Squarefree u →
    X^2≤2*p^(7*X.factorization p)

def Dividing.Nine.no_parameter_power : Prop :=
  ∀ {A X V s : ℤ}, 129≤A → A%8=1 → 210*A^5<32768*X^2 → 4*X^4≤(A+8)*V →
    0<V → 2*V=2+s*(X^2-1) → (2*X^2+2-s)^2=A*V → ¬V∣A^15

def Dividing.Nine.Fifth.no_parameter_power : Prop :=
  ∀ {A X V s : ℤ}, 129≤A → A%8=1 → 210*A^5<32768*X^2 → 4*X^4≤(A+8)*V →
    0<V → 2*V=2+s*(X^2-1) → (2*X^2+2-s)^2=A*V → ¬V∣A^17

def Dividing.Nine.common_parameter : Prop :=
  ∀ {X V B : ℕ} {A : ℤ}, V*B=X^8 →
    4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2 → (↑(V.gcd B):ℤ)∣A

def Dividing.Nine.odd_separated : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^17 ∧ ¬B∣V^17

def Shared.center_straddle : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      77*(x+1).factorization p < 9*(y+1).factorization p ∧
      9*(y+1).factorization q < 13*(x+1).factorization q

def Shared.no_center_half : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^2∣(x+1)^17

def Shared.no_center_77 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^9∣(x+1)^77

def Shared.center_low : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ¬(x+1)^13∣(y+1)^9

def Shared.center_jump_77 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 77*(x+1).factorization p < 9*(y+1).factorization p

def Shared.cubefree_extremes : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    (∀ p : ℕ, p.Prime → ¬p^3∣x+1) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p=9*(x+1).factorization p ∧
      (y+1).factorization q=(x+1).factorization q

def Regular.sixty : Prop :=
  ∀ {x y R S s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → x+1=R*S → R.Coprime S → 1<R → 1<S →
    y+1=(x+1)*R^8 → y-x=x*(x+1)*(x+2)*s → 2∣x+1 → 60∣x+1

def Regular.sixty_six : Prop :=
  ∀ {x y R S s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → x+1=R*S → R.Coprime S → 1<R → 1<S →
    y+1=(x+1)*R^8 → y-x=x*(x+1)*(x+2)*s → 2∣x+1 →
    60∣x+1 ∧ 2^105<x+1 ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧ ¬(y∣x^66 ∧ y+2∣(x+2)^66)

def Shared.even_center_cases : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    2^105≤x+1 ∧
      ((60∣x+1 ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧ ¬(y∣x^66 ∧ y+2∣(x+2)^66)) ∨
       (8∣x+1 ∧ (¬y∣x^79) ∧ (¬y+2∣(x+2)^79) ∧ ¬(y∣x^158 ∧ y+2∣(x+2)^158)))

def Shared.even_center_ninth : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    2^105≤x+1 ∧ (60∣x+1 ∨ 8∣x+1) ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧ ¬(y∣x^66 ∧ y+2∣(x+2)^66)

def Shared.even_center_index : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    (¬60∣x+1) → 8∣x+1 ∧ ∃ V B Z n : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ 26≤n ∧ ¬8∣n+1 ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (B*(n+1)) ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤B

def Dividing.Nine.Fifth.no_nineteenth : Prop :=
  ∀ {A X V s : ℤ}, 129≤A → A%8=1 → 210*A^5<32768*X^2 → 4*X^4≤(A+8)*V →
    0<V → 2*V=2+s*(X^2-1) → (2*X^2+2-s)^2=A*V → ¬V∣A^19

def Dividing.Nine.odd_nineteen : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^19 ∧ ¬B∣V^19

def Shared.center_straddle_43 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      43*(x+1).factorization p < 5*(y+1).factorization p ∧
      5*(y+1).factorization q < 7*(x+1).factorization q

def Shared.no_center_43 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^5∣(x+1)^43

def Shared.center_low_7 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ¬(x+1)^7∣(y+1)^5

def Shared.center_jump_43 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 43*(x+1).factorization p < 5*(y+1).factorization p

def Regular.odd_jumps : Prop :=
  ∀ {x y R S s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → x+1=R*S → R.Coprime S → 1<R → 1<S →
    y+1=(x+1)*R^8 → y-x=x*(x+1)*(x+2)*s → (x+1)%2=1 → s%2=1 →
    2^938<x+1 ∧ (x+1)^2 ≡ 1 [MOD 5] ∧ (¬y∣x^215) ∧ (¬y+2∣(x+2)^215) ∧ ¬(y∣x^430 ∧ y+2∣(x+2)^430)

def Regular.odd_forty : Prop :=
  ∀ {x y R S s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → x+1=R*S → R.Coprime S → 1<R → 1<S →
    y+1=(x+1)*R^8 → y-x=x*(x+1)*(x+2)*s → (x+1)%2=1 → s%2=1 →
    (x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39

def Shared.even_center_799 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    (¬60∣x+1) → 8∣x+1 ∧ 2^799<x+1 ∧ (¬y∣x^227) ∧ (¬y+2∣(x+2)^227) ∧ ¬(y∣x^454 ∧ y+2∣(x+2)^454)

def Shared.even_center_orbit : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    (¬60∣x+1) → 8∣x+1 ∧ ∃ V B Z n : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧
      66≤n ∧ ¬8∣n+1 ∧ ¬9∣n+1 ∧ ¬21∣n+1 ∧ ¬33∣n+1 ∧ ¬49∣n+1 ∧
      ((∀ p : ℕ, p.Prime → p∣n+1 → p∣Z) ∧
       (if 4∣n+1 then 8 else if 2∣n+1 then 7 else 6) ≤ (x+1).primeFactors.card ∧
       (let k := if 2∣n+1 then (n+1)/2 else if 4∣n then n+1 else 2*n+1
        Z < 5*(k/4+1)*4^(k/4)) ∧
       (n+1).primeFactorsList.length≤3 ∧
       (n+1∣Z ∨ ∃ p : ℕ, p.Prime ∧ n+1=p^3) ∧
       (2∣n+1 → ∃ p : ℕ, 41<p ∧ p.Prime ∧ p∣Z ∧ (n+1=2*p ∨ n+1=4*p)) ∧
       (Odd (n+1) → (n+1).Prime ∨
         (∃ p q : ℕ, n+1=p*q ∧ p.Prime ∧ q.Prime ∧ p≤q ∧ p%4=3) ∨
         (∃ p q r : ℕ, n+1=p*q*r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧
           p%4=3 ∧ q%4=3 ∧ r < 2*(p*q/4)+3 ∧ Z^2 < 2^(p+1) ∧ 23≤p ∧
           (n+1∣Z → 47≤p) ∧ (47≤p ∨ n+1=p^3))) ∧
       (∀ p : ℕ, p.Prime → ¬p^4∣2*n+1) ∧
       (∀ p : ℕ, p.Prime → p^2∣2*n+1 → 2*n+1<p^4) ∧
       (4≤(2*n+1).primeFactorsList.length →
         ∃ p m r : ℕ, 2*n+1=p*(r*m) ∧ p=(2*n+1).minFac ∧ p.Prime ∧ r.Prime ∧
           p%4=3 ∧ 2≤m.primeFactorsList.length ∧
           ∀ q, q.Prime → q∣m → p<q ∧ q≤r ∧ q%8=1 ∧ (p*q)^2≤2*n+1) ∧
       (5≤(2*n+1).primeFactorsList.length →
         ∃ p q v : ℕ, 2*n+1=p*v ∧ p=(2*n+1).minFac ∧ q=v.minFac ∧
           p%4=3 ∧ p<q ∧ q%8=1 ∧ (p∣q-1 ∨ p∣q+1) ∧ 6*p≤q+1 ∧
           p*(6*p-1)^4 ≤ 2*n+1)) ∧
      (∀ p : ℕ, p.Prime → p∣n+1 → p≠2 → p≤41 → ¬2∣n+1 ∧ p∣Z ∧ p%4=3) ∧
      (¬5∣2*n+1 ∧ ¬13∣2*n+1 ∧ ¬29∣2*n+1 ∧ ¬37∣2*n+1) ∧
      (¬9∣2*n+1 ∧ ¬21∣2*n+1 ∧ ¬33∣2*n+1 ∧ ¬49∣2*n+1) ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (B*(n+1)) ∧
      2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤B

def Shared.odd_center_938 : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2*(y-x)=x*(x+1)*(x+2)*s →
    (x+1)%2=1 → s%4=2 → 2^938<x+1 ∧ ((x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39) ∧
    (¬y∣x^215) ∧ (¬y+2∣(x+2)^215) ∧ ¬(y∣x^430 ∧ y+2∣(x+2)^430)

def Dividing.Nine.Turn.deep_height : Prop :=
  ∀ {X A s : ℤ}, 1000≤X → 74≤s → 129≤A → A%8=1 → s%2=1 → s≤2*X^2+2 →
    A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2 →
    ∃ f : ℤ, 7500<f ∧ 1024^2*A < (f+4096)^2 ∧ A^6*(f-8)<8388608*X^2

def Dividing.Nine.Turn.endpoint_size : Prop :=
  ∀ {A X V f j : ℤ}, 129≤A → 6≤j → 2*j*(j+1)+25≤A → 7500<f →
    1024^2*A<(f+4096)^2 → A^6*(f-8)<8388608*X^2 → 4*X^4≤(A+8)*V → 0<V → 5*j^21<4*V

def Dividing.Nine.Sixth.no_parameter_power : Prop :=
  ∀ {A X V s : ℤ}, 129≤A → A%8=1 →
    (∃ f : ℤ, 7500<f ∧ 1024^2*A < (f+4096)^2 ∧ A^6*(f-8)<8388608*X^2) → 4*X^4≤(A+8)*V →
    0<V → 2*V=2+s*(X^2-1) → (2*X^2+2-s)^2=A*V → ¬V∣A^21

def Dividing.Nine.Sixth.odd_twenty_one : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^21 ∧ ¬B∣V^21

def Shared.center_straddle_95 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      95*(x+1).factorization p < 11*(y+1).factorization p ∧
      11*(y+1).factorization q < 15*(x+1).factorization q

def Shared.no_center_95 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^11∣(x+1)^95

def Shared.center_low_15 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ¬(x+1)^15∣(y+1)^11

def Shared.center_jump_95 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 95*(x+1).factorization p < 11*(y+1).factorization p

def Shared.ninth_twelve : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    (¬y∣x^12) ∧ (¬y+2∣(x+2)^12) ∧ ¬(y∣x^22 ∧ y+2∣(x+2)^22)

def Shared.no_mixed_22 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^22 ∧ y+1∣(x+1)^9 ∧ y+2∣(x+2)^22)

def Shared.dividing_jump_22 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∃ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      (if i=1 then 9 else 22)*(x+i).factorization p < (y+i).factorization p

def Dividing.window13 : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^9 →
    1024*(x+1)^22<s^13 ∧ (x+1)^61 < 8*(y+1)^13 ∧ (y+1)^13 < 8*(x+1)^69

def Shared.even_multiplier_window : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=0 →
    2^67*(x+1)^130<s^67 ∧ (x+1)^331<(y+1)^67 ∧ (y+1)^67<(x+1)^339

def Shared.even_multiplier_jumps : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=0 →
    2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)

def Dividing.Nine.Sixth.no_twenty_third : Prop :=
  ∀ {A X V s : ℤ}, 129≤A → A%8=1 →
    (∃ f : ℤ, 7500<f ∧ 1024^2*A < (f+4096)^2 ∧ A^6*(f-8)<8388608*X^2) → 4*X^4≤(A+8)*V →
    0<V → 2*V=2+s*(X^2-1) → (2*X^2+2-s)^2=A*V → ¬V∣A^23

def Dividing.Nine.Sixth.odd_twenty_three : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^23 ∧ ¬B∣V^23

def Shared.center_straddle_26 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      26*(x+1).factorization p < 3*(y+1).factorization p ∧
      3*(y+1).factorization q < 4*(x+1).factorization q

def Shared.no_center_26 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^3∣(x+1)^26

def Shared.center_low_4 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ¬(x+1)^4∣(y+1)^3

def Shared.center_jump_26 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 26*(x+1).factorization p < 3*(y+1).factorization p

def Shared.fourth_free_extremes : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    (∀ p : ℕ, p.Prime → ¬p^4∣x+1) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p=9*(x+1).factorization p ∧
      (y+1).factorization q=(x+1).factorization q

def Shared.no_endpoint_eighths : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^8 ∧ y+2∣(x+2)^8)

def Shared.no_endpoint_ninths : Prop :=
  ∀ {x y : ℕ}, x<y → 2^56<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^9 ∧ y+2∣(x+2)^9)

def Shared.no_endpoint_tenths : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^10 ∧ y+2∣(x+2)^10)

def Shared.endpoint_jump_ten : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < (y+i).factorization p

def Dividing.window15_tight : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^9 →
    32768*(x+1)^26<s^15 ∧ (x+1)^71 < (y+1)^15 ∧ (y+1)^15 < (x+1)^79

def Dividing.Nine.Seventh.both_twenty_five : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → s%2=1 → y+1∣(x+1)^9 →
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^25 ∧ ¬B∣V^25

def Shared.even_center_ten : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2∣x+1 → y+1∣(x+1)^9 →
    (¬60∣x+1) → 6 ≤ (x+1).primeFactors.card ∧
    10 ≤ (x*(x+1)*(x+2)).primeFactors.card

def Shared.no_center_113 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^13∣(x+1)^113

def Shared.center_separated_113 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      113*(x+1).factorization p < 13*(y+1).factorization p ∧
      13*(y+1).factorization q < 17*(x+1).factorization q

def Shared.center_straddle_61 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      113*(x+1).factorization p < 13*(y+1).factorization p ∧
      13*(y+1).factorization q < 17*(x+1).factorization q ∧
      ((x+1)^5≤y+1 → 61*(x+1).factorization p < 7*(y+1).factorization p) ∧
      (y+1≤(x+1)^5 → 7*(y+1).factorization q < 9*(x+1).factorization q)

def Shared.center_separated_61 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      61*(x+1).factorization p < 7*(y+1).factorization p ∧
      7*(y+1).factorization q < 9*(x+1).factorization q

def Shared.no_center_61 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → ¬(y+1)^7∣(x+1)^61

def Shared.center_low_9 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ¬(x+1)^9∣(y+1)^7

def Shared.center_jump_61 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 61*(x+1).factorization p < 7*(y+1).factorization p

def Shared.center_spread_52 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      52*(x+1).factorization p*(x+1).factorization q +
      7*(x+1).factorization p*(y+1).factorization q <
      7*(y+1).factorization p*(x+1).factorization q

def Shared.center_fourth_obstruction : Prop :=
  ∀ {x y V B : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → y+1=(x+1)*V → x+2∣y+2 → (x+1)^9=(y+1)*B →
    ((y+1)^13∣(x+1)^113 ∨ (x+1)^17∣(y+1)^13) →
    ∃ p : ℕ, p.Prime ∧ p^13∣x+1 ∧ p^4∣V.gcd B

def Shared.endpoint_seven : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ y∣x^7 ∧ ¬ y+2∣(x+2)^7

def Shared.dividing_jumps_seven : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∀ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      7*(x+i).factorization p < (y+i).factorization p

def Shared.center_ne_1023 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x+1≠1023

def Shared.no_endpoint_elevenths : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ (y∣x^11 ∧ y+2∣(x+2)^11)

def Shared.endpoint_jump_eleven : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      11*(x+i).factorization p < (y+i).factorization p

def Dividing.window16 : Prop :=
  ∀ {x y s : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2*(y-x)=x*(x+1)*(x+2)*s → y+1∣(x+1)^9 →
    (x+1)^14<2^7*s^8 ∧ (x+1)^38<2^15*(y+1)^8 ∧ (y+1)^8<2^15*(x+1)^42

def Shared.center_mass : Prop :=
  ∀ {x y H : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 0<H →
    ((y+1)^7∣H*(x+1)^61 ∨ (x+1)^9∣H*(y+1)^7) → x+1<2^175*H^8

def Shared.center_denominators : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 →
    x+1<2^175*((y+1)^7/((y+1)^7).gcd ((x+1)^61))^8 ∧
    x+1<2^175*((x+1)^9/((x+1)^9).gcd ((y+1)^7))^8

def Shared.center_common : Prop :=
  ∀ {x y V B : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → y+1=(x+1)*V → x+2∣y+2 → (x+1)^9=(y+1)*B →
    (V.gcd B)^15<2^30*(x+1)^4

def Shared.center_jump_35 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2^268≤x+1 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 35*(x+1).factorization p < 4*(y+1).factorization p

def Shared.no_center_35 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2^268≤x+1 → ¬(y+1)^4∣(x+1)^35

def Shared.center_separated_35 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2^268≤x+1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      35*(x+1).factorization p < 4*(y+1).factorization p ∧
      4*(y+1).factorization q < 5*(x+1).factorization q

def Shared.center_low_5 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2^268≤x+1 →
    ¬(x+1)^5∣(y+1)^4

def Shared.center_jump_79 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2^5429≤x+1 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 79*(x+1).factorization p < 9*(y+1).factorization p

def Shared.no_center_79 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → 2^5429≤x+1 → ¬(y+1)^9∣(x+1)^79

def Shared.center_separated_79 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2^5429≤x+1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      79*(x+1).factorization p < 9*(y+1).factorization p ∧
      9*(y+1).factorization q < 11*(x+1).factorization q

def Shared.center_low_11 : Prop :=
  ∀ {x y : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+1∣y+1 → x+2∣y+2 → y+1∣(x+1)^9 → 2^5429≤x+1 →
    ¬(x+1)^11∣(y+1)^9

def Shared.center_profile : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∃ p : ℕ, p.Prime ∧ p ∣ x+1 ∧ 8*(x+1).factorization p < (y+1).factorization p ∧
      (y+1 ∣ (x+1)^9 → ∃ q : ℕ, q.Prime ∧ q ∣ x+1 ∧ q≠p ∧
        (y+1).factorization q < 2*(x+1).factorization q)

def Shared.dividing_jumps_eight : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 8 else 6)*(x+i).factorization p < (y+i).factorization p

def Shared.aligned_four : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x%4=y%4 → 4 ≤ (x*(x+2)).primeFactors.card

def Shared.dividing_four : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    4 ≤ (x*(x+2)).primeFactors.card

def Shared.dividing_six_primes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    6 ≤ (x*(x+1)*(x+2)).primeFactors.card

def Shared.unused_either : Prop :=
  ∀ {x y s : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → s%24=16 →
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      ((q ∣ s+1 ∧ Odd ((s+1).factorization q) ∧ ¬q ∣ x*(x+2)) ∨
       (q ∣ s-2 ∧ Odd ((s-2).factorization q) ∧ ¬q ∣ x+1))

def Shared.centre_of_square : Prop :=
  ∀ {x y m : ℕ}, 0 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*(2*(1+m^2)) → x%2=1 → ¬3 ∣ m → 3 ∣ x+1

def Shared.odd_base : Prop :=
  ∀ {x y s q : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → (2 ∣ x ∨ 8 ∣ s) → 3 ∣ x+1 →
    q.Prime → q ∣ s+1 → ¬q ∣ x*(x+2) → (s+1).primeFactors.card ≤ 3 →
    ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ x*(x+2) ∧
      p%3=1 ∧ (s%4≠2 → p%12=1) ∧ (8 ∣ s → p%24=1) ∧
      (p^(2*k+1))%s = 1%s ∧ (2*p^(2*k+1))%(s*(x+1)) = 2%(s*(x+1))

def Shared.four_sign : Prop :=
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 →
    2*(y-x)=x*(x+1)*(x+2)*s → (2 ∣ x ∨ 8 ∣ s) → 3 ∣ x+1 → ¬3 ∣ s →
    (∀ p : ℕ, p.Prime → p ∣ s+1 → p%3=1 → (s%4≠2 → p%12=1) →
      (8 ∣ s → p%24=1) → ∀ k : ℕ, ¬ (p^(2*k+1))%s = 1%s) →
    4 ≤ (s+1).primeFactors.card

def Shared.Val.valuation_bound : Prop :=
  ∀ {x y s U V W : ℕ}, 1<x → x<y →
    (∀ i < 3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W → 2*(y-x)=x*(x+1)*(x+2)*s →
    let E := (((s+1).gcd (V-1))^5).gcd (U*W)
    let F := ((s-2)^3).gcd V
    let Q := (208*s-17)*(s-2)^3 + ((415*s-1752)*s^2+(2892*s-1016))*V
    E*F ∣ Q ∧ s^4 < 232*(x+1)^2 * (((s+1)^5/E)*((s-2)^3/F))

def Shared.multiplier_bounds : Prop :=
  ∀ {x y s U V W : ℕ}, 1<x → x<y →
    (∀ i < 3, (x+i).primeFactors=(y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W → 2*(y-x)=x*(x+1)*(x+2)*s →
    let E := (((s+1).gcd (V-1))^3).gcd (U*W)
    let L := ((s+1)^3/E)*((s-2)^5/((s-2)^5).gcd V)
    let D := ((s+1)^3/E)*((s-2)^3/((s-2)^3).gcd V)
    (s < 1154*L ∨ s^6 < 19000*(x+1)^2*L) ∧
    (∃ t : ℕ, (s+1)^3*(s-2)^3*t = ((s-2)^3+(5*s^2+s+23)*V) * D ∧
      s ∣ 16*t+30*D ∧ 10*s^3*t < 27*(x+1)^2*D) ∧
    ((s+1)^3 ∣ U*W →
      ((s-2)^3 ∣ V → s^4 < 45*(x+1)^2) ∧
      ((s-2)^4 ∣ V → s^5 < 2333*(x+1)^2) ∧
      ((s-2)^5 ∣ V → s^6 < 19000*(x+1)^2))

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
    b ≤ 1000000000 →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤
      min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)

def multiplier_gap : Prop :=
  ∀ {a b h : ℕ}, a < b → 0 < h → b ∣ h*a^2 → b+1 ∣ h*(a+1)^2 →
    let d := (b-a)/(Nat.gcd a b * Nat.gcd (a+1) (b+1))
    b*(b+1)*d^2 ≤ h*(b-a)^2 ∧ d^2 < h

def power_gap : Prop :=
  ∀ {a b i j : ℕ}, a < b → b ∣ a^(i+2) → b+1 ∣ (a+1)^(j+2) →
    ((b-a)/(Nat.gcd a b * Nat.gcd (a+1) (b+1)))^2 <
      (Nat.gcd a b)^i * (Nat.gcd (a+1) (b+1))^j

def Mixed.classification : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    ((a+1 ∣ b+1 ∧ b ∣ a^3) ∨ (a ∣ b ∧ b+1 ∣ (a+1)^3)) →
    b+1 = (a+1)^2 ∧ (∃ k : ℕ, a+2 = 2^k) ∧
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) = 1

def Cubic.power_seven : Prop :=
  ∀ {x : ℤ} {k : ℕ}, x^3-x+1 = 7^k → k ≤ 1

def Divisible.fourth_cap : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    a ∣ b → a+1 ∣ b+1 → (b ∣ a^4 ∨ b+1 ∣ (a+1)^4) →
    b+1 = (a+1)^2 ∧
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) = 1

def SquareCube.first : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → 32 ≤ b → b ∣ a^2 → b+1 ∣ (a+1)^3 →
    Nat.gcd a b < 3*(a^2/b) ∧ b^3 < 9*a^4

def SquareCube.second : Prop :=
  ∀ {a b : ℕ}, a < b → 32 ≤ b+1 → b ∣ a^3 → b+1 ∣ (a+1)^2 →
    Nat.gcd (a+1) (b+1) ≤ 3*((a+1)^2/(b+1)) ∧ (b+1)^3 < 9*(a+1)^4

def CubicCaps.size : Prop :=
  ∀ {a b : ℕ}, 1000 ≤ a → a < b → b ∣ a^3 → b+1 ∣ (a+1)^3 → b^3 < 4*a^5

def Divisible.crossed_fourth_interval : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    ((a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) →
    a^3 < b^2 ∧ b+1 < (a+1)^3

def CubicCaps.thirty_two : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (¬ a ∣ b) → (¬ a+1 ∣ b+1) → b ∣ a^3 → b+1 ∣ (a+1)^3 →
    ∃ n : ℕ, 32 ≤ n ∧ n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b

def CubicCaps.sharp : Prop :=
  ∀ {a b : ℕ}, 1000 ≤ a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (¬ a ∣ b) → (¬ a+1 ∣ b+1) → b ∣ a^3 → b+1 ∣ (a+1)^3 →
    5*b^3 < a^5

def SquareStep.first : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → 1000000000 ≤ b →
    b ∣ a^2 → b+1 ∣ (a+1)^3 → b^4 < 76*a^5

def SquareStep.second : Prop :=
  ∀ {a b : ℕ}, a < b → 1000000000 ≤ b+1 →
    b ∣ a^3 → b+1 ∣ (a+1)^2 → (b+1)^4 < 76*(a+1)^5

def CubicCaps.short_gap : Prop :=
  ∀ {n t k : ℤ}, 32 ≤ n → 0 ≤ k →
    k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27) →
    t ≤ 44*n ∨ 2*t^2 ≤ n^3

def CubicCaps.square_gap : Prop :=
  ∀ {n t k : ℤ}, 32 ≤ n → 0 ≤ k →
    k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27) →
    t ≤ 6400*n ∨ t^4 < n^5

def CubicCaps.height : Prop :=
  ∀ {a b : ℕ}, 300000 ≤ a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (¬ a ∣ b) → (¬ a+1 ∣ b+1) → b ∣ a^3 → b+1 ∣ (a+1)^3 →
    (b^2 < 89*a^3 ∨ b^7 < 13*a^11) ∧
    (b^2 < 12900*a^3 ∨ b^11 < 100*a^17)

def Mixed.fourth : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    ((a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) →
    b+1 = (a+1)^2 ∧ (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) = 1

def CubicCaps.fourth_gap : Prop :=
  ∀ {n t k : ℤ}, 32 ≤ n → 0 ≤ k →
    k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27) →
    t ≤ 2000000*n ∨ 16*t^6 ≤ n^7

def CubicCaps.finer_height : Prop :=
  ∀ {a b : ℕ}, 300000 ≤ a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (¬ a ∣ b) → (¬ a+1 ∣ b+1) → b ∣ a^3 → b+1 ∣ (a+1)^3 →
    b^2 < 4030000*a^3 ∨ b^15 < 25*a^23

def SquareStep.first_eleven : Prop :=
  ∀ {a b : ℕ}, 0 < a → 4*10^31 ≤ b → b ∣ a^2 → b+1 ∣ (a+1)^3 → b^9 < 800*a^11

def SquareStep.second_eleven : Prop :=
  ∀ {a b : ℕ}, 4*10^31 ≤ b+1 → b ∣ a^3 → b+1 ∣ (a+1)^2 → (b+1)^9 < 800*(a+1)^11

def triple_square : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y → x.primeFactors = y.primeFactors →
    (x+1).primeFactors = (y+1).primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    ¬(y ∣ x^2 ∧ y+1 ∣ (x+1)^2) ∧ ¬(y+1 ∣ (x+1)^2 ∧ y+2 ∣ (x+2)^2) ∧
    ¬(y ∣ x^2 ∧ y+2 ∣ (x+2)^2)

def triple_cube : Prop :=
  ∀ {x y : ℕ}, x < y → ¬ (y ∣ x^3 ∧ y+1 ∣ (x+1)^3 ∧ y+2 ∣ (x+2)^3)

def Mixed.triple : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y → x.primeFactors = y.primeFactors →
    (x+1).primeFactors = (y+1).primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    (x ∣ y → ¬ (y+1 ∣ (x+1)^4)) ∧
    (x+1 ∣ y+1 → ¬ (y ∣ x^4) ∧ ¬ (y+2 ∣ (x+2)^4)) ∧
    (x+2 ∣ y+2 → ¬ (y+1 ∣ (x+1)^4))

def weighted_sum : Prop :=
  ∀ {x y i j k n : ℕ}, 0 < x → x < y → x.primeFactors = y.primeFactors →
    (x+1).primeFactors = (y+1).primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    0 < n → y^i ∣ x^n → (y+1)^j ∣ (x+1)^n → (y+2)^k ∣ (x+2)^n →
    i+j+k < n

def reciprocal_sum : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y → x.primeFactors = y.primeFactors →
    (x+1).primeFactors = (y+1).primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    y ∣ x^i → y+1 ∣ (x+1)^j → y+2 ∣ (x+2)^k →
    i*j + i*k + j*k < i*j*k

def three_primes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y → x.primeFactors = y.primeFactors →
    (x+1).primeFactors = (y+1).primeFactors → (x+2).primeFactors = (y+2).primeFactors →
    ∃ p ∈ y.primeFactors, ∃ q ∈ (y+1).primeFactors, ∃ r ∈ (y+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      (x.factorization p : ℚ)/y.factorization p +
      ((x+1).factorization q : ℚ)/(y+1).factorization q +
      ((x+2).factorization r : ℚ)/(y+2).factorization r < 1

def fourth_reverse : Prop :=
  ∀ {x y p q r : ℕ}, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    (∀ i < 3, y+i ∣ (x+i)^4) → 0 < p → 0 < q → 0 < r →
    x ∣ y^p → x+1 ∣ (y+1)^q → x+2 ∣ (y+2)^r →
    (1:ℚ)/(4*p-1) + (1:ℚ)/(4*q-1) + (1:ℚ)/(4*r-1) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99

def no_fourth_cube : Prop :=
  ∀ {x y : ℕ}, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    (∀ i < 3, y+i ∣ (x+i)^4) → (∀ i < 3, x+i ∣ (y+i)^3) → False

def no_outer_fourths : Prop :=
  ∀ {x y : ℕ}, x < y → (x+1).primeFactors = (y+1).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    ¬ (y ∣ x^4 ∧ y+2 ∣ (x+2)^4)

def no_reverse_ten : Prop :=
  ∀ {x y i j k : ℕ}, x < y → (∀ n < 3, (y+n).primeFactors ⊆ (x+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    ¬ (x+i ∣ (y+i)^10 ∧ x+j ∣ (y+j)^10 ∧ x+k ∣ (y+k)^10)

def joint_power : Prop :=
  ∀ {X Y e f : ℕ}, 0 < e → 0 < f → Y ∣ X^e → X ∣ Y^f →
    X^(e-1)*Y^(f-1) ∣ (X.gcd Y)^(e*f-1)

def joint_height : Prop :=
  ∀ {x y n a b c i j k : ℕ}, 0 < x → x < y → 0 < n →
    x^a*y^i ∣ (x.gcd y)^n →
    (x+1)^b*(y+1)^j ∣ ((x+1).gcd (y+1))^n →
    (x+2)^c*(y+2)^k ∣ ((x+2).gcd (y+2))^n →
    x^(a+b+c)*y^(i+j+k) < ((if 2 ∣ y then 2 else 1)*y)^n

def Fourths.height : Prop :=
  ∀ {x y : ℕ}, 100000000 ≤ y →
    y ∣ x^4 → y+1 ∣ (x+1)^4 → y+2 ∣ (x+2)^4 →
    (y+1)^3 < 45*(x+1)^5

def Fourths.reverse_cubes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    y ∣ x^4 → y+1 ∣ (x+1)^4 → y+2 ∣ (x+2)^4 →
    x ∣ y^3 → x+1 ∣ (y+1)^3 → x+2 ∣ (y+2)^3 → y < 2^53

def Fourths.reverse_ratios : Prop :=
  ∀ {x y s t u p q r : ℕ}, 0 < x → x < y → 2^56 < y →
    y ∣ x^4 → y+1 ∣ (x+1)^4 → y+2 ∣ (x+2)^4 →
    0 < p → 0 < q → 0 < r → s ≤ p → t ≤ q → u ≤ r →
    x^s ∣ y^p → (x+1)^t ∣ (y+1)^q → (x+2)^u ∣ (y+2)^r →
    (s:ℚ)/(4*p-s) + (t:ℚ)/(4*q-t) + (u:ℚ)/(4*r-u) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99

def Fourths.reverse_exponents : Prop :=
  ∀ {x y p q r : ℕ}, 0 < x → x < y → 2^56 < y →
    y ∣ x^4 → y+1 ∣ (x+1)^4 → y+2 ∣ (x+2)^4 →
    0 < p → 0 < q → 0 < r →
    x ∣ y^p → x+1 ∣ (y+1)^q → x+2 ∣ (y+2)^r →
    (1:ℚ)/(4*p-1) + (1:ℚ)/(4*q-1) + (1:ℚ)/(4*r-1) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99

def Fourths.decreasing : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y → 2^56 < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    y ∣ x^4 → y+1 ∣ (x+1)^4 → y+2 ∣ (x+2)^4 →
    ∃ p ∈ x.primeFactors, ∃ q ∈ (x+1).primeFactors, ∃ r ∈ (x+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      y.factorization p < x.factorization p ∧
      (y+1).factorization q < (x+1).factorization q ∧
      (y+2).factorization r < (x+2).factorization r ∧
      (y.factorization p : ℚ)/(4*x.factorization p-y.factorization p) +
      ((y+1).factorization q : ℚ)/(4*(x+1).factorization q-(y+1).factorization q) +
      ((y+2).factorization r : ℚ)/(4*(x+2).factorization r-(y+2).factorization r) <
        if 2 ∣ y then (125:ℚ)/462 else 25/99

def Reverse.cubes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    (y+1 ∣ (x+1)^3 → y+2 ∣ (x+2)^3 → ¬ x ∣ y^2) ∧
    (y ∣ x^3 → y+2 ∣ (x+2)^3 → ¬ x+1 ∣ (y+1)^2) ∧
    (y ∣ x^3 → y+1 ∣ (x+1)^3 → ¬ x+2 ∣ (y+2)^2)

def Reverse.squares : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    (x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 → ¬ y ∣ x^2) ∧
    (x ∣ y^2 → x+2 ∣ (y+2)^2 → ¬ y+1 ∣ (x+1)^2) ∧
    (x ∣ y^2 → x+1 ∣ (y+1)^2 → ¬ y+2 ∣ (x+2)^2)

def Joint.powers : Prop :=
  ∀ {X Y a b e f : ℕ}, b ≤ e → a ≤ f → Y^b ∣ X^e → X^a ∣ Y^f →
    X^(a*(e-b))*Y^(b*(f-a)) ∣ (X.gcd Y)^(e*f-a*b)

def Joint.sum : Prop :=
  ∀ {y g f r A B C s t u L M : ℕ}, 0 < y → 0 < A → 0 < B → 0 < C → 0 < M →
    y^s ≤ g^A → y^t ≤ f^B → y^u ≤ r^C → (g*f*r)^M < y^L →
    (s:ℚ)/A + (t:ℚ)/B + (u:ℚ)/C < (L:ℚ)/M

def Joint.exponents : Prop :=
  ∀ {x y i j k u v e f h p q r L M : ℕ}, 0 < x → x < y → 0 < v → y^u ≤ x^v →
    1 < e*p → 1 < f*q → 1 < h*r →
    y+i ∣ (x+i)^e → y+j ∣ (x+j)^f → y+k ∣ (x+k)^h →
    x+i ∣ (y+i)^p → x+j ∣ (y+j)^q → x+k ∣ (y+k)^r → 0 < M →
    ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^M < y^L →
    ((u*(e-1)+v*(p-1) : ℕ) : ℚ)/↑(v*(e*p-1)) +
    ((u*(f-1)+v*(q-1) : ℕ) : ℚ)/↑(v*(f*q-1)) +
    ((u*(h-1)+v*(r-1) : ℕ) : ℚ)/↑(v*(h*r-1)) < (L:ℚ)/M

def Tight.square_cube_sharp : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → x < y → 2^87 ≤ y → i < 3 → j < 3 → i ≠ j →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y^4 ≤ 2^7*x^5

def Tight.square_fourth : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → x < y → 2^29 ≤ y → i < 3 → j < 3 → i ≠ j →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y^2 ≤ 2^7*x^3

def Tight.height : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    2^87 < y ∧ y^3 ≤ 2^12*x^4 ∧
    (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k)

def Tight.losses_four : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    2^42 < y ∧ y^2 ≤ 2^7*x^3 ∧
    (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k) ∧
    2^19*((x+i).gcd (y+i))^20 < y^11

def Tight.individual : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (¬ x+i ∣ (y+i)^6) ∧ (¬ x+j ∣ (y+j)^13) ∧ (¬ x+k ∣ (y+k)^23)

def Tight.individual_four : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    (¬ x+i ∣ (y+i)^2) ∧ (¬ x+j ∣ (y+j)^6) ∧ (¬ x+k ∣ (y+k)^7)

def Tight.reverse_28 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^87 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (x+i ∣ (y+i)^28 ∧ x+j ∣ (y+j)^28 ∧ x+k ∣ (y+k)^28)

def Tight.gap_41 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^87 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) →
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)

def Tight.reverse_9 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^42 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    ¬ (x+i ∣ (y+i)^9 ∧ x+j ∣ (y+j)^9 ∧ x+k ∣ (y+k)^9)

def Tight.reverse_10 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^52 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    ¬ (x+i ∣ (y+i)^10 ∧ x+j ∣ (y+j)^10 ∧ x+k ∣ (y+k)^10)

def Tight.gap_13 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^42 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^4 → y+k ∣ (x+k)^5 →
    (x+i ∣ (y+i)^13 ∧ x+j ∣ (y+j)^13 ∧ x+k ∣ (y+k)^13) →
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)

def Reverse.fourth : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    ∀ {i j : ℕ}, i < 3 → j < 3 → i ≠ j → y+i ∣ (x+i)^3 →
      ¬ y+j ∣ (x+j)^4

def Reverse.witness : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    ∀ {i j : ℕ}, i < 3 → j < 3 → i ≠ j → y+i ∣ (x+i)^3 →
      ∃ p ∈ (y+j).primeFactors, 4*(x+j).factorization p < (y+j).factorization p

def Reverse.central : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    x ∣ y^2 → x+2 ∣ (y+2)^2 → ¬ y+1 ∣ (x+1)^3

def Tight.adjacent : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → 2^106 ≤ y → i < 3 → (i+1=j ∨ j+1=i) →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y^9 ≤ 2^10*x^11

def Tight.no_overlap : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)) →
    2^129 < y ∧
    ¬ (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) ∧
    ((i+1=j ∨ j+1=i) → ¬ (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44))

def Tight.gap_ceiling : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → y < 2^804

def Tight.adjacent_ceiling : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (i+1=j ∨ j+1=i) → (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → y < 2^468

def Tight.comparison : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → x^70258 < 2^1413126*y^54326

def Tight.smaller_ceiling : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → x < 2^642

def Tight.adjacent_smaller : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → (i+1=j ∨ j+1=i) → x < 2^382

def Tight.smooth : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^87 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) →
    ∀ {p : ℕ}, 2^14 ≤ p ∨ (i+1=j ∨ j+1=i) ∧ 2^9 ≤ p →
    (y+i).factorization p = 2*(x+i).factorization p ∧
    (y+j).factorization p = 3*(x+j).factorization p ∧
    (y+k).factorization p = 7*(x+k).factorization p

def Reverse.no_cubes : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    (¬ y ∣ x^3) ∧ (¬ y+1 ∣ (x+1)^3) ∧ (¬ y+2 ∣ (x+2)^3)

def Reverse.three_gains : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    x.primeFactors = y.primeFactors → (x+1).primeFactors = (y+1).primeFactors →
    (x+2).primeFactors = (y+2).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    ∃ p ∈ y.primeFactors, ∃ q ∈ (y+1).primeFactors, ∃ r ∈ (y+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      3*x.factorization p < y.factorization p ∧
      3*(x+1).factorization q < (y+1).factorization q ∧
      3*(x+2).factorization r < (y+2).factorization r

def Reverse.outer_fourths : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y → 2^56 ≤ y → (x+1).primeFactors = (y+1).primeFactors →
    x ∣ y^2 → x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 →
    ¬ (y ∣ x^4 ∧ y+2 ∣ (x+2)^4)

def Tight.far : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → x < y → 2^250 ≤ y → i < 3 → j < 3 →
    (i+2=j ∨ j+2=i) → y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y^9 ≤ 2^9*x^11

def Tight.uniform_ceiling : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → y < 2^468

def Tight.uniform_smaller : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) → x < 2^382

def Tight.short_quotients : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^87 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) →
    (x+i)^2 < 2^300*(y+i) ∧ (x+j)^3 < 2^695*(y+j)

def Tight.smooth_512 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    2^87 ≤ y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) →
    ∀ {p : ℕ}, 2^9 ≤ p →
    (y+i).factorization p = 2*(x+i).factorization p ∧
    (y+j).factorization p = 3*(x+j).factorization p ∧
    (y+k).factorization p = 7*(x+k).factorization p

def Tight.boxes : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) →
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A ≤ 52 ∧ 2 ≤ C ∧ C ≤ 146 ∧
      0 < I ∧ I ≤ 4 ∧ 0 < J ∧ J ≤ 8 ∧
      D ∣ A^39 ∧ E ∣ C^39 ∧ D*I^40 < 2^81 ∧ E^2*J^40 < 2^122 ∧
      K = A*(A^40/D)^2*I ∧ L = C^2*(C^40/E)^3*J ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ 2^47 ≤ K ∧ K < 2^300 ∧ 2^114 ≤ L ∧ L < 2^695 ∧
      8 ≤ L/K ∧ L/K ≤ (x+i)+7 ∧ x+i ≤ L/K+7 ∧ A*(A^40/D) ∣ x+i

def Tight.reverse_41 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)

def Tight.large_drop : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 41*(y+s).factorization p < (x+s).factorization p ∧
      p^42 ∣ x+s

def triple_mod_eight : Prop :=
  ∀ {x y : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x%8 = y%8 ∨ x%8 = 0 ∧ y%8 = 6 ∨ x%8 = 6 ∧ y%8 = 0

def crossed_square_cube : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → 0 < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → (i+2=j ∨ j+2=i) →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → x%8 ≠ y%8 →
    8 ∣ x+i ∧ 2 ∣ y+i ∧ ¬4 ∣ y+i ∧ 2 ∣ x+j ∧ ¬4 ∣ x+j ∧ (y+j)%16 = 8

def crossed_multiplier : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → 0 < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → (i+2=j ∨ j+2=i) →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → x%8 ≠ y%8 →
    let B := ((x+i).gcd (y+i))^2/(y+i)
    B%16 = (if i=0 then 6 else 10) ∧ 6 ≤ B

def Tight.far_odd : Prop :=
  ∀ {x y i j : ℕ}, 0 < x → x < y → 2^129 ≤ y → ¬ 2 ∣ y →
    i < 3 → j < 3 → (i+2=j ∨ j+2=i) →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y^9 ≤ 2^13*x^11

def Tight.gap_44 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)

def Tight.dyadic : Prop :=
  ∀ {x y n : ℕ}, x < y → (2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)) →
    2^n ∣ y-x → (2^n ∣ x ∧ 2^n ∣ y) ∨ (2^n ∣ x+2 ∧ 2^n ∣ y+2)

def Tight.residues_44 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    (x%8 = 0 ∨ x%8 = 6) ∧ (y%8 = 0 ∨ y%8 = 6)

def Tight.ordinary_drop : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x)) →
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 44*(y+s).factorization p < (x+s).factorization p ∧
      p^45 ∣ x+s

def Next.ceiling_42 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) →
    y < 2^649

def Next.ceiling_43 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) →
    y < 2^1027

def Next.ceiling_44 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    y < 2^2324

def Next.boxes : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) →
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A*I ≤ 34 ∧ 2 ≤ C ∧ C^2*J ≤ 211^2 ∧
      0 < I ∧ I ≤ 4 ∧ 0 < J ∧ J ≤ 8 ∧
      D ∣ A^40 ∧ E ∣ C^40 ∧ D*I^41 < 2^84 ∧ E*J^20 < 2^64 ∧
      K = A*(A^41/D)^2*I ∧ L = C^2*(C^41/E)^3*J ∧
      (x+i)^2 = (y+i)*K ∧ (x+j)^3 = (y+j)*L ∧
      2^47 ≤ K ∧ K < 2^414 ∧ 2^114 ≤ L ∧ L < 2^946 ∧
      (K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186)) ∧
      (L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ (L/K+7) % (A*(A^41/D)) ≤ 14

def Next.reverse_42 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42)

def Next.large_drop : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 42*(y+s).factorization p < (x+s).factorization p ∧
      p^43 ∣ x+s

def Search43.reverse_43 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ¬ (x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43)

def Search43.large_drop : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 43*(y+s).factorization p < (x+s).factorization p ∧
      p^44 ∣ x+s

def Aligned.endpoint : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    ((2 ∣ x+i ∧ ¬4 ∣ x+i ∧ 2 ∣ y+i ∧ ¬4 ∣ y+i) → y < 2^1222) ∧
    ((2 ∣ x+j ∧ ¬4 ∣ x+j ∧ 2 ∣ y+j ∧ ¬4 ∣ y+j) → y < 2^860) ∧
    ((2 ∣ x+k ∧ ¬4 ∣ x+k ∧ 2 ∣ y+k ∧ ¬4 ∣ y+k) → y < 2^450)

def Aligned.ceiling_44 : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    x%8 = y%8 → y < 2^1222

def Aligned.neutral_bound : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    (∏ p ∈ (x+i).primeFactors.filter (fun p => (x+i).factorization p = (y+i).factorization p),
      p^((x+i).factorization p)) *
    (∏ p ∈ (x+j).primeFactors.filter (fun p => (x+j).factorization p = (y+j).factorization p),
      p^((x+j).factorization p)) *
    (∏ p ∈ (x+k).primeFactors.filter (fun p => (x+k).factorization p = (y+k).factorization p),
      p^((x+k).factorization p)) ≤ 5

def Aligned.odd_change : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    x%8 = y%8 → ∀ s < 3, ∀ p ∈ (x+s).primeFactors, p ≠ 2 →
      (x+s).factorization p ≠ (y+s).factorization p

def Aligned.neutral_three : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    (∏ p ∈ (x+i).primeFactors.filter (fun p => (x+i).factorization p = (y+i).factorization p),
      p^((x+i).factorization p)) *
    (∏ p ∈ (x+j).primeFactors.filter (fun p => (x+j).factorization p = (y+j).factorization p),
      p^((x+j).factorization p)) *
    (∏ p ∈ (x+k).primeFactors.filter (fun p => (x+k).factorization p = (y+k).factorization p),
      p^((x+k).factorization p)) ≤ 3

def Aligned.neutral_location : Prop :=
  ∀ {x y i j k : ℕ}, 0 < x → x < y →
    (∀ n < 3, (x+n).primeFactors = (y+n).primeFactors) →
    i < 3 → j < 3 → k < 3 → i ≠ j → j ≠ k → i ≠ k →
    y+i ∣ (x+i)^2 → y+j ∣ (x+j)^3 → y+k ∣ (x+k)^7 →
    (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) →
    ∀ s < 3, ∀ p ∈ (x+s).primeFactors,
      (x+s).factorization p = (y+s).factorization p →
      (x+s).factorization p = 1 ∧
      ((p=2 ∧ x%8 = y%8) ∨ (p=3 ∧ x%8 ≠ y%8 ∧ s ≠ k))

def Cross.odd_parts : Prop :=
  ∀ {x y r s u v : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x%8 = 0 → y%8 = 6 → x = 2^r*u → y+2 = 2^s*v →
    u%2 = 1 → v%2 = 1 →
    u%4 = 3 ∧ v%4 = 1 ∧ (Even r → Odd s → v%8 = 1) ∧ (Odd r → Even s → u%8 = 7)

def Cross.cube_row : Prop :=
  ∀ {x y i j L : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    i < 3 → j < 3 → (i+2=j ∨ j+2=i) →
    y+i ∣ (x+i)^2 → (x+j)^3 = (y+j)*L → x%8 ≠ y%8 →
    (y%32 = if i=0 then 6 else 24) ∧ L%4 = 1

def Cross.cube_quotient : Prop :=
  ∀ {x y i j r u L : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    i < 3 → j < 3 → (i+2=j ∨ j+2=i) →
    y+i ∣ (x+i)^2 → (x+j)^3 = (y+j)*L → x%8 ≠ y%8 →
    x+i = 2^r*u → u%2 = 1 → Even r →
    (y%64 = if i=0 then 6 else 56) ∧ L%8 = 1

def Cross.middle_row_512 : Prop :=
  ∀ {x y i j r u v L n M : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (i=0 ∧ j=2 ∨ i=2 ∧ j=0) →
    x+i = 2^r*u → y+j = 2^7*v → u%2 = 1 → v%2 = 1 →
    9 ≤ r → (x+j)^7 = (y+j)*L →
    (n=2 ∨ n=3) → (x+1)^n = (y+1)*M →
    L%4 = 1 ∧ M%512 = if i=2 ∧ n=2 then 129 else 383

def Cross.middle_row : Prop :=
  ∀ {x y i j r u v L n M : ℕ}, 0 < x → 0 < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    (i=0 ∧ j=2 ∨ i=2 ∧ j=0) →
    x+i = 2^r*u → y+j = 2^7*v → u%2 = 1 → v%2 = 1 →
    10 ≤ r → Even r → (x+j)^7 = (y+j)*L →
    (n=2 ∨ n=3) → (x+1)^n = (y+1)*M →
    L%8 = 1 ∧ M%1024 = if i=2 ∧ n=2 then 129 else 895

def restrictions : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    1000000000 < b ∧
    (∀ h : ℕ, 0 < h → b ∣ h*a^2 → b+1 ∣ h*(a+1)^2 →
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p)^2 < h) ∧
    (a ∣ b → ¬ b+1 ∣ (a+1)^4) ∧
    (a+1 ∣ b+1 → ¬ b ∣ a^4) ∧
    (b ∣ a^3 → b+1 ∣ (a+1)^3 → 346572 < a ∧ 5*b^3 < a^5 ∧
      (b^2 < 89*a^3 ∨ b^7 < 13*a^11) ∧
      (b^2 < 12900*a^3 ∨ b^11 < 100*a^17) ∧
      (b^2 < 4030000*a^3 ∨ b^15 < 25*a^23) ∧
      (b ∣ a^2 → 4*10^31 ≤ b → b^9 < 800*a^11) ∧
      (b+1 ∣ (a+1)^2 → 4*10^31 ≤ b+1 → (b+1)^9 < 800*(a+1)^11) ∧
      (b ∣ a^2 → b^4 < 76*a^5) ∧ (b+1 ∣ (a+1)^2 → (b+1)^4 < 76*(a+1)^5) ∧
      (b ∣ a^2 → b^3 < 9*a^4) ∧ (b+1 ∣ (a+1)^2 → (b+1)^3 < 9*(a+1)^4))

end MeanScaleReference
