import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Totient

/-! # Independent statements for matches of length three -/

set_option autoImplicit false
set_option exponentiation.threshold 23000
namespace MatchReference
open Real

def match_height : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    log ((y:ℝ)+1) ≤ 3.596992*log ((x:ℝ)+1)+20.345

def match_power : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (y+1)^5 < 2^147*(x+1)^18

def match_power_tight : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (y+1)^67 < 2^1967*(x+1)^241

def match_center_ten : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^10 → x+1<2^128

def match_center_eleven : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^11 → x+1<2^446

def match_endpoint_seventeen : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y∣x^17 → y+2∣(x+2)^17 → x+1<2^1217

def match_no_center_nine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬ y+1∣(x+1)^9

def match_center_jump : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p

def match_center_jumps : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      (if 2^446≤x+1 then 11 else if 2^128≤x+1 then 10 else 9)*(x+1).factorization p
        < (y+1).factorization p

def match_power_ten : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y+1∣(x+1)^10 → (y+1)^3 < 2^93*(x+1)^10

def match_power_eleven : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y+1∣(x+1)^11 → (y+1)^31 < 2^962*(x+1)^104

def match_power_fourteen_tight : Prop :=
  ∀ {x y : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y+1∣(x+1)^14 → (y+1)^28 < 2^1132*(x+1)^95

def SquareRate.full_gcd : Prop :=
  ∀ {x y h k V B : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    y+1=(x+1)*V → V*B=(x+1)^h → 5*(k+1)≤h →
    (((38134087880:ℕ):ℝ)*h+((42625745960:ℕ):ℝ))*log ((y:ℝ)+1) + ((42625745960:ℕ):ℝ)*log ((V^k).gcd B) ≤
      (((137167930090:ℕ):ℝ)*h+((42625745960:ℕ):ℝ))*log ((x:ℝ)+1) + ((1061770668200:ℕ):ℝ)*h

def match_center_ten_small : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^10 → x+1<2^65

def match_center_eleven_small : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^11 → x+1<2^105

def match_center_fourteen : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^14 → x+1<2^627

def match_center_fifteen : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^15 → x+1<2^4421

def match_center_fraction : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^14∣(x+1)^127

def match_center_ratio : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 127*(x+1).factorization p < 14*(y+1).factorization p

def match_center_82_9 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^9∣(x+1)^82

def match_ratio_82_9 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 82*(x+1).factorization p < 9*(y+1).factorization p

def match_center_19_2 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^2∣(x+1)^19

def match_ratio_19_2 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 19*(x+1).factorization p < 2*(y+1).factorization p

def match_center_ten_fine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^10 → x+1<2^47

def match_center_eleven_fine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^11 → x+1<2^85

def match_center_fourteen_fine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^14 → x+1<2^606

def match_center_fifteen_fine : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^15 → x+1<2^4398

def match_center_67_7 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^7∣(x+1)^67

def match_ratio_67_7 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 67*(x+1).factorization p < 7*(y+1).factorization p

def match_center_48_5 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^5∣(x+1)^48

def match_ratio_48_5 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 48*(x+1).factorization p < 5*(y+1).factorization p

def match_center_29_3 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → (y+1)^3∣(x+1)^29 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      (((x+1).factorization p=3 ∧ (y+1).factorization p=29) ∨
       ((x+1).factorization p=6 ∧ (y+1).factorization p=58))

def match_ratio_29_3 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 29*(x+1).factorization p ≤ 3*(y+1).factorization p

def match_no_center_29_3 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → ¬(y+1)^3∣(x+1)^29

def match_strict_29_3 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 29*(x+1).factorization p < 3*(y+1).factorization p

def match_center_ten_exact : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^10 →
    x+1<2^47 ∧
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ (y+1).factorization p = 10*(x+1).factorization p

def match_ratio_at_least_ten : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 10*(x+1).factorization p ≤ (y+1).factorization p

def match_center_ten_defect : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1∣(x+1)^10 →
    let X := x+1
    let Y := y+1
    let D := X / X.gcd (X^10/Y)
    1<D ∧ D≤23170 ∧
    ∀ p : ℕ, p.Prime → p∣X → Y.factorization p=10*X.factorization p →
      p^(X.factorization p)∣D

def Benelux.tenExcess_iff : Prop :=
  ∀ {X Y a b : ℕ}, 0<X → 0<Y →
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    let E := Y / Y.gcd (X^10)
    E^b ∣ P^a ↔ Y^b ∣ X^(10*b+a)

def match_high_split : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    let E := Y / Y.gcd (X^10)
    let L := X/P
    let W := Y/(X*P^9*E)
    3≤P ∧ (2∣P → 8∣P) ∧ P*L=X ∧ P.Coprime L ∧
    E.primeFactors ⊆ P.primeFactors ∧ (X*P^9*E)*W=Y ∧ W.Coprime P ∧
    E.Coprime L ∧ W∣L^9 ∧
    ∀ p : ℕ, p.Prime → p∣L → W.factorization p < 9*L.factorization p

def match_high_mass : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    let E := Y / Y.gcd (X^10)
    X^8 < 2^1080*E^13 ∧
      (X < 2^47*E^2 ∨ (X^5 < 2^70*E^16 ∧ P^8 < 8*X^2))

def match_high_rational : Prop :=
  ∀ {x y a b : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 0<b → (y+1)^b∣(x+1)^(10*b+a) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    X^(8*b)<2^(1080*b)*P^(13*a) ∧
    (2^720≤X → X^b<P^(2*a))

def match_high_upper : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    let E := Y / Y.gcd (X^10)
    P^45*E^5 < 2^147*X^13 ∧ P^5 < 2^59*X

def match_high_average : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    let E := Y / Y.gcd (X^10)
    (2^227≤X → P<E) ∧ (2^484≤X → P^2<E) ∧ (2^5324≤X → P^3<E)

def match_high_trade : Prop :=
  ∀ {x y t : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    ((2^94≤X ∧ P^(4*t)≤X) ∨ (2^720≤X ∧ P^(2*t)≤X)) →
    ∃ p : ℕ, p.Prime ∧ p∣P ∧ (10+t)*X.factorization p < Y.factorization p

def match_concentration_count : Prop :=
  ∀ {S : Finset (ℕ × ℕ)} {n f : ℕ}, (∀ a∈S,
    let x := a.1
    let y := a.2
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧ (∀ i<3, x+i∣y+i) ∧
    2^n≤x+1 ∧ x+1<2^(n+1) ∧ ∃ p : ℕ, p.Prime ∧ E≤2^f*p^(E.factorization p)) →
    S.card ≤ 2^(79*n/100+f+123)

def match_concentration_share : Prop :=
  ∀ {S : Finset (ℕ × ℕ)} {n : ℕ}, (∀ a∈S,
    let x := a.1
    let y := a.2
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧ (∀ i<3, x+i∣y+i) ∧
    2^n≤x+1 ∧ x+1<2^(n+1) ∧ ∃ p : ℕ, p.Prime ∧ E^2≤(p^(E.factorization p))^3) →
    S.card ≤ 2^(99*n/100+123)

def match_concentration_candidates : Prop :=
  ∀ {x p f : ℕ}, p.Prime → p∣x+1 →
    (2^(490+5*f)≤x+1 ∨ 2^(56+f)≤p^(9*(x+1).factorization p)) →
    let X := x+1
    let B := p^(9*X.factorization p)
    ∃ i j : ℕ, IsLeast {k : ℕ |
      X^8<2^1080*(2^f*p^k)^13 ∧ (X<2^47*(2^f*p^k)^2 ∨ X^5<2^70*(2^f*p^k)^16)} i ∧
      IsLeast {k : ℕ | 2^155*X^3 < (B*p^k)^5} j ∧
      ∀ y : ℕ, x<y → (∀ l<3, (x+l).primeFactors=(y+l).primeFactors) →
        (∀ l<3, x+l∣y+l) → 10*X.factorization p≤(y+1).factorization p →
        let E := (y+1) / Nat.gcd (y+1) (X^10)
        E≤2^f*p^(E.factorization p) →
        let candidate := fun k : ℕ => x + x*X*(x+2)*
          ((2 * ∑ l ∈ Finset.range (9*X.factorization p+k), (X^2)^l) % p^(9*X.factorization p+k))/2
        y=candidate i ∨ (X<2^(5720+55*f) ∧ B<2^(110+f) ∧ y=candidate j)

def match_concentration_far : Prop :=
  ∀ {x y p r a b : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → p∣x+1 → 0<b → (max a b)^20≤x+1 →
    (x+1)^3≤(p^r)^4 → (b*(x+1))^2 ≡ a^2 [MOD p^r] →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x+1 < 2^820*(E/p^(E.factorization p))^9

def match_concentration_away : Prop :=
  ∀ {x y p r a b : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → p∣x+1 → 0<b → (max a b)^20≤x+1 →
    (x+1)^3≤(p^r)^4 → (b*(x+1))^2 ≡ a^2 [MOD p^r] → 2^820≤x+1 →
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧ 10*(x+1).factorization q < (y+1).factorization q

def match_concentration_neighbors : Prop :=
  ∀ {x y p r : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 21≤r → 2^820≤x+1 → (x+1=p^r+p ∨ x+1+p=p^r) →
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧ 10*(x+1).factorization q < (y+1).factorization q

def match_concentration_order : Prop :=
  ∀ {x y p q a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → Odd q → y+1=(x+1)*p^(q^a) →
    5<p ∧ (p<q → 31≤p) ∧ (Odd (x+1) → p%8=1) ∧
    (∀ j : ℕ, p=2^j+1 → q=3 ∧ 3∣x+1 ∧ x%4=2)

def Benelux.Shared.mersenne_factors : Prop :=
  ∀ {x y m q a : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → y+1=(x+1)*2^(m*q^a) → q.Prime → Odd q →
    (m=2 ∧ q=3) ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u≠v ∧ u∣2^m-1 ∧ v∣2^m-1

def Benelux.Shared.prime_power_predecessor : Prop :=
  ∀ {x y w q a t j : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → y+1=(x+1)*w^(q^a) → w=t^j+1 → t.Prime → q.Prime → Odd q →
    (q=3 ∧ t=3 ∧ 3∣x+2) ∨ (q∣x+1 ∧ ∃ b : ℕ, 1≤b ∧ b≤j ∧ t^b∣x ∧ q∣t^b+1)

def Benelux.Shared.order_descent : Prop :=
  ∀ {x y w q a : ℕ}, 0<x → x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x∣y → x+2∣y+2 → y+1=(x+1)*w^(q^a) → 1<w → q.Prime → w<q →
    ∃ d : ℕ, 3≤d ∧ d∣w-1 ∧ d+2∣w-1 ∧ d∣x ∧ d+2∣x+2 ∧ x ≡ d [MOD q] ∧
      (∃ u : ℕ, u.Prime ∧ u∣d ∧ u∣y/x) ∧ (∃ v : ℕ, v.Prime ∧ v∣d+2 ∧ v∣(y+2)/(x+2))

def Benelux.excess_spacing_min : Prop :=
  ∀ {p s X₁ X₂ Y₁ Y₂ V₁ V₂ : ℕ}, p.Prime → 2≤s → 0<X₁ → 0<X₂ → 0<Y₁ → 0<Y₂ →
    Y₁=X₁*V₁ → Y₂=X₂*V₂ → p∣X₁ → p∣X₂ →
    2*V₁+(s-2)=s*X₁^2 → 2*V₂+(s-2)=s*X₂^2 →
    let D₁ := p^((Y₁ / Nat.gcd Y₁ (X₁^10)).factorization p)
    let D₂ := p^((Y₂ / Nat.gcd Y₂ (X₂^10)).factorization p)
    1 < min D₁ D₂ →
    let T := min D₁ D₂ * p^7
    X₁ ≡ X₂ [MOD T] ∨ T∣X₁+X₂

def Benelux.excess_gap : Prop :=
  ∀ {p X Y₁ Y₂ V₁ V₂ s₁ s₂ : ℕ}, p.Prime → 0<X → 0<Y₁ → 0<Y₂ →
    Y₁=X*V₁ → Y₂=X*V₂ → p∣X → 2≤s₁ → 2≤s₂ →
    2*V₁+(s₁-2)=s₁*X^2 → 2*V₂+(s₂-2)=s₂*X^2 →
    let D₁ := p^((Y₁ / Nat.gcd Y₁ (X^10)).factorization p)
    let D₂ := p^((Y₂ / Nat.gcd Y₂ (X^10)).factorization p)
    1<D₁ → 1<D₂ → s₁<s₂ → 1024*min D₁ D₂ ≤ s₂-s₁

def match_concentration_scaled : Prop :=
  ∀ {x y p r a b : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<b →
    2^7*(max a b)^2≤p^(9*(x+1).factorization p) → (x+1)^2*((max a b)^2)^3≤(p^r)^3 →
    (b*(x+1))^2 ≡ a^2 [MOD p^r] →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x+1 < 2^454*(E/p^(E.factorization p))^5

def match_concentration_cofactor : Prop :=
  ∀ {x y p a k L : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<a → x+1=p^a*L → (x+1)^2≤(p^k)^3 →
    L^2 ≡ 1 [MOD p^k] →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x+1 < 2^454*(E/p^(E.factorization p))^5

def match_concentration_powers : Prop :=
  ∀ {x y p a k L : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<a → x+1=p^a*L → (L=p^k+1 ∨ L+1=p^k) →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x+1 < 2^454*(E/p^(E.factorization p))^5

def match_concentration_factor : Prop :=
  ∀ {x y p a k L : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<a → x+1=p^a*L → (L=p^k+1 ∨ L+1=p^k) →
    2^454≤x+1 →
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣L ∧ 10*(x+1).factorization q < (y+1).factorization q ∧
      (q^((x+1).factorization q))^5 < 2^59*(x+1) ∧ (q=2 → 8∣x+1)

def match_concentration_prime_power : Prop :=
  ∀ {x y p a k q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<a → q.Prime → x+1=p^a*q^m →
    (q^m=p^k+1 ∨ q^m+1=p^k) → p^a≤(q^m)^3 → x+1<2^454

def match_concentration_exponents : Prop :=
  ∀ {x y p a k q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<a → q.Prime → x+1=p^a*q^m →
    (q^m=p^k+1 ∨ q^m+1=p^k) → a+3≤3*k → a+k≤454

def match_dividing_count : Prop :=
  ∀ {S : Finset (ℕ × ℕ)} {n r T : ℕ}, (∀ a∈S,
    let x := a.1
    let y := a.2
    x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
    (∀ i<3, x+i∣y+i) ∧ x+1<2^n) →
    9328*n/15625+32+2*n≤(r+2)*T →
    let B := 9328*n/15625+32
    S.card≤B*2^(B+T+r)

def match_dividing_rates : Prop :=
  ∀ {S : Finset (ℕ × ℕ)} {n : ℕ}, (∀ a∈S,
    let x := a.1
    let y := a.2
    x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
    (∀ i<3, x+i∣y+i) ∧ x+1<2^n) →
    (220≤n → S.card≤2^(n-1)) ∧ (1000≤n → S.card≤2^(3*n/4)) ∧
    (4096≤n → S.card≤2^(2*n/3)) ∧ (1200000≤n → S.card≤2^(3*n/5))

def match_dividing_sample : Prop :=
  ∀ {S : Finset (ℕ × ℕ)}, (∀ a∈S,
    let x := a.1
    let y := a.2
    x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
    (∀ i<3, x+i∣y+i) ∧ x+1<2^1000) →
    S.card≤2^739

def log_singlePart_lower : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    let S := (∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p)
    0.10986*log ((x:ℝ)+1)+0.8085*log s < log S+47.193*log ((2:ℕ):ℝ)

def singlePart_lower : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    x+1 < 2^355*(∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p)^10

def singlePart_skipped : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    (∀ p : ℕ, p.Prime → (x+1).factorization p=1 → (y+1).factorization p≠2) →
    x+1 < 2^324*(∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p)^10

def singlePart_prime_quotient : Prop :=
  ∀ {x y p k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^k →
    x+1 < 2^324*(∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p)^10

def simple_neutral_prime : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^355≤x+1 →
    ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1

def simple_neutral_outside : Prop :=
  ∀ {x y p k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^k → 2^324≤x+1 →
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1

def prime_quotient_power_cofactor : Prop :=
  ∀ {x y p k a b q : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^k → x+1=p^a*q^b → 2≤b → x+1<2^324

def selected_cofactor_one : Prop :=
  ∀ {x y p q e m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^324≤x+1 → p.Prime → q.Prime → 0<e → x+1=p^e*q^m →
    10*(x+1).factorization p≤(y+1).factorization p → m=1

def square_quotient_split : Prop :=
  ∀ {x y z n : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1=(x+1)*z^2 → (n=x ∨ n=x+2) →
    x+1<2^85*(Nat.gcd n (z-1))^5 ∧ x+1<2^85*(Nat.gcd n (z+1))^5

def square_quotient_endpoint_cofactor : Prop :=
  ∀ {x y z n m q a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1=(x+1)*z^2 → (n=x ∨ n=x+2) → q.Prime → n=m*q^a →
    x+1<2^90*m^5

def match_concentration_joint : Prop :=
  ∀ {x y R L M b A : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x+1=R*L →
    R∣(∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p≤(y+1).factorization p), p^((x+1).factorization p)) →
    0<b → b≤R^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD M] →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    let G := Nat.gcd (R^7*E) M
    G^32*(x+1)^7 < 2^3413*(A*E)^32 ∧ (2^454≤x+1 → G<2^7*A*E)

def match_concentration_signed : Prop :=
  ∀ {x y p e L k A b : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → x+1=p^e*L →
    0<b → b≤(p^e)^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)] →
    2^7*A≤(p^e)^7 → (x+1)^2*A^3≤(p^k)^3 →
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    x+1<2^454*(E/p^(E.factorization p))^5

def match_concentration_ends : Prop :=
  ∀ {x y T : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^454≤x+1 → (y=x*T ∨ y+2=(x+2)*T) →
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p≤(y+1).factorization p), p^((x+1).factorization p)
    let E := (y+1) / Nat.gcd (y+1) ((x+1)^10)
    (T:ℤ) ≡ a [ZMOD ↑(P^9*E)] → P^11<2^9*a.natAbs^2

def match_two_primes : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^324≤x+1 → p.Prime → q.Prime → 0<e → x+1=p^e*q^m →
    10*(x+1).factorization p≤(y+1).factorization p →
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^22*s<q ∧ y+1=(x+1)*p^j

def match_two_residue : Prop :=
  ∀ {x y p e q m k A b : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^324≤x+1 → p.Prime → q.Prime → 0<e → 0<m → 0<k →
    x+1=p^e*q^m → p^k≤(q^m)^2 →
    0<b → b≤(p^e)^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*(↑(q^m):ℤ)^2 ≡ a [ZMOD ↑(p^k)] →
    m=1 ∧ 2^22*p^k<q^m*A ∧ (p^k)^5<2^155*(x+1)^3*A^5

def match_two_near : Prop :=
  ∀ {x y p e q m k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k → 0<t → 0<c →
    x+1=p^e*q^m → 2*c≤p^k → (q^m=t*p^k+c ∨ q^m+c=t*p^k) →
    x+1<2^324 ∨ (m=1 ∧ 2^22<(t+1)*c^2 ∧ x+1<2^214*((t+1)*c^2)^5)

def match_two_neighbors : Prop :=
  ∀ {x y p e q m k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k →
    x+1=p^e*q^m → (q^m=p^k+1 ∨ q^m+1=p^k) → x+1<2^324 ∧ e+k≤324

def Benelux.Concentration.quadratic_bound : Prop :=
  ∀ {M V X s : ℕ} {A B C : ℤ}, 2<s → 2*V+(s-2)=s*X^2 → M∣V →
    (M:ℤ)∣A*X^2+B*X+C → B≠0 →
    M≤(((s:ℤ)*(A+C)-2*A)^2-s*(s-2)*B^2).natAbs

def Benelux.Concentration.endpoint_bound : Prop :=
  ∀ {M V X s T : ℕ} {a b : ℤ}, 2<s → 2*V+(s-2)=s*X^2 → M∣V →
    (X*V+1=(X+1)*T ∨ X*V+T=X*T+1) → b≠0 → b*T ≡ a [ZMOD M] →
    M≤((s:ℤ)*b*(b-2*a)+2*a^2).natAbs

def Benelux.Concentration.cofactor_gcd : Prop :=
  ∀ {X P L M V s b A D : ℕ} {a : ℤ}, 2<s → 2*V+(s-2)=s*X^2 → X=P*L →
    P^9*D∣V → 0<b → b≤P^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD M] →
    Nat.gcd (P^7*D) M < s*A

def Benelux.Concentration.signed_exact : Prop :=
  ∀ {M V X s : ℕ} {a b : ℤ}, 2≤s → 2*V+(s-2)=s*X^2 → M∣V →
    b*X^2 ≡ a [ZMOD M] → s*(a-b).natAbs+2*b.natAbs<M → (s:ℤ)*a=(s-2)*b

def match_multiplier : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    (s*P)^5 < 2^176*X^3 ∧ (2^260≤X → 32*s*P^2<X) ∧ (2^324≤X → 2^95*s*P<X)

def match_multiplier_ninth : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^61≤x+1 →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    (s*P)^5 < 2^158*X^3 ∧ (2^324≤X → 2^98*s*P<X)

def match_power_order : Prop :=
  ∀ {x y i k w j N B : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → x+k=N*B →
    let X := x+1
    let Y := y+1
    let P := ∏ p ∈ X.primeFactors.filter
      (fun p => 10*X.factorization p ≤ Y.factorization p), p^(X.factorization p)
    (2^85*B^5≤x+1 ∨ 2^260≤x+1 ∧ B≤P) →
    ∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d

def match_neutral : Prop :=
  ∀ {x y V B : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1=(x+1)*V → 0<B →
    (∀ p : ℕ, p.Prime → p∣x+1 → p∣V ∨ p∣B) → (x+1)^8<2^464*B^17

def match_incomparable : Prop :=
  ∀ {x y z V W : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → 2^23≤x+1 →
    y+1=(x+1)*V → z+1=(x+1)*W → V∣W → y=z

def match_two_unique : Prop :=
  ∀ {x y z p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → 2^58≤x+1 →
    p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m → y=z

def match_two_pure : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^58≤x+1 →
    p.Prime → q.Prime → 0<e → x+1=p^e*q^m → p^e≤q^m →
    10*(x+1).factorization p≤(y+1).factorization p ∧
    (x+1)^8<2^464*q^17 ∧ ∃ j : ℕ, y+1=(x+1)*p^j

def match_two_separation : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^61≤x+1 →
    p.Prime → q.Prime → 0<e → x+1=p^e*q^m → p^e≤q^m → 2*p^e<q

def match_two_orders : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    2^324≤x+1 →
    p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m → p≤q →
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^95*s<q ∧ y+1=(x+1)*p^j ∧
      (∀ d : ℕ, p^d ≡ 1 [MOD x] ↔ j∣d) ∧ (∀ d : ℕ, p^d ≡ 1 [MOD x+2] ↔ j∣d) ∧
      j∣Nat.gcd x.totient (x+2).totient ∧ (x+1)^2≤p^(Nat.gcd x.totient (x+2).totient)

def match_two_periods : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    2^324≤x+1 →
    p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m → p≤q →
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^98*s<q ∧ y+1=(x+1)*p^j ∧
      (∀ k : ℕ, 0<k → p^(2*k) ≡ 1 [MOD q] →
        j<k ∧ q≤(s-2)*p^(k-j)+2 ∧ (x+1)^2*q<2*p^k ∧
        (8*s*(s-2)^2≤q*(p^e)^4 → (x+1)^2*q^2<20*p^k)) ∧
      (∀ a b k : ℕ, 0<a → 0<b → a<q →
        2^96<a^2*Nat.dist (b*q) (a*p^k) ∨ q<5*b*Nat.dist (b*q) (a*p^k)) ∧
      (∀ k t : ℕ, j=2*e+3*k → s≠2+2*(p^e)^2*t^3) ∧
      (∀ k t : ℕ, j=2*e+4*k → s≠2+8*(p^e)^2*t^4)

def match_two_near_sharp : Prop :=
  ∀ {x y p e q m k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k → 0<t → 0<c →
    x+1=p^e*q^m → 2*c≤p^k → (q^m=t*p^k+c ∨ q^m+c=t*p^k) →
    (x+1)^2<2^158*(t*c^2+(c-1))^5 ∧ (2^324≤x+1 → 2^98<t*c^2+(c-1))

def match_two_neighbors_sharp : Prop :=
  ∀ {x y p e q m k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k →
    x+1=p^e*q^m → (q^m=p^k+1 ∨ q^m+1=p^k) → x+1<2^79 ∧ e+k≤79

def match_two_no_neighbors : Prop :=
  ∀ {x y p e q m k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k →
    x+1=p^e*q^m → (q^m=p^k+1 ∨ q^m+1=p^k) → False

def square_endpoint_cofactor : Prop :=
  ∀ {x y P z m q a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x+1=P*(m*q^a) → (x+1)*P^9∣y+1 →
    (y=x*z^2 ∨ y+2=(x+2)*z^2) → q.Prime → x+1<2^239*m^10

def square_endpoint_pure : Prop :=
  ∀ {x y q m z p e j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^46≤x+1 → p.Prime → q.Prime →
    x+1=p^e*q^m → y+1=(x+1)*p^j → (y=x*z^2 ∨ y+2=(x+2)*z^2) → m=1

def square_endpoint_pure_cut : Prop :=
  ∀ {x y q m z p e j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → q.Prime → x+1=p^e*q^m →
    y+1=(x+1)*p^j → (y=x*z^2 ∨ y+2=(x+2)*z^2) → x+1<2^208

def square_endpoint_cut : Prop :=
  ∀ {x y P q m z : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x+1=P*q^m → (x+1)*P^9∣y+1 →
    (y=x*z^2 ∨ y+2=(x+2)*z^2) → q.Prime → x+1<2^208

def square_endpoint_below_ten : Prop :=
  ∀ {x y z : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^239≤x+1 → (y=x*z^2 ∨ y+2=(x+2)*z^2) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p<10*(x+1).factorization p ∧
      (y+1).factorization q<10*(x+1).factorization q

def square_endpoint_below_three : Prop :=
  ∀ {x y z : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^3085≤x+1 → (y=x*z^2 ∨ y+2=(x+2)*z^2) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p<3*(x+1).factorization p ∧
      (y+1).factorization q<3*(x+1).factorization q

def match_remainder : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → p≠q → 0<e → 0<m → x+1=p^e*q^m →
    let X := x+1
    let hit := fun P : ℕ => P^45<2^147*X^13 ∧ ∃ i : ℕ, 3 ≤ i ∧
      P^(5*(i+1))<2^147*X^13 ∧ (2*P^i%(X^2-1))∣2*X^2
    1000<X ∧ (hit (p^e) ∨ hit (q^m))

def match_two_base_bound : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m →
    (x+1)^8<2^464*(max p q)^17

def match_two_large_prime : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → p≠q → 0<e → 0<m → x+1=p^e*q^m →
    256≤max p q

def match_two_odd_distance : Prop :=
  ∀ {x y p e q m k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → q.Prime → 0<e → 0<m → 0<k →
    Odd t → Odd c → x+1=p^e*q^m → (q^m=t*p^k+c ∨ q^m+c=t*p^k) → 15<t*c

def match_excess_ratio : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^25≤x+1 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    s^106*(x+1)^23<2^10192*E^106

def match_concentration_short : Prop :=
  ∀ {x y p e L k A b : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → x+1=p^e*L →
    0<b → b≤(p^e)^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)] →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    2^392*(A*F)^5≤x+1 → ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3

def match_excess_near : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    x+1<2^392*(c^2*F)^5 ∨ (x+1)^2<2^158*((t+1)*c^2)^5

def match_excess_near_bounded : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) → t<2^125 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    x+1<2^392*(c^2*F)^5

def selected_cofactor_le_two : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^54≤x+1 → p.Prime → x+1=p^e*q^m →
    10*(x+1).factorization p≤(y+1).factorization p → m≤2

def selected_cofactor_one_200 : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^200≤x+1 → p.Prime → q.Prime → 0<e →
    x+1=p^e*q^m → 10*(x+1).factorization p≤(y+1).factorization p → m=1

def match_two_one_200 : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^200≤x+1 → p.Prime → q.Prime → 0<e →
    x+1=p^e*q^m → p^e≤q^m → m=1

def match_two_repeated : Prop :=
  ∀ {x y p e q m s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^58≤x+1 → p.Prime → q.Prime → 0<e →
    x+1=p^e*q^m → p^e≤q^m → m≠1 → 2*(y-x)=x*(x+1)*(x+2)*s →
    m=2 ∧ x+1<2^200 ∧ p^e<2^11 ∧ s<2^23 ∧ 2^23<q

def selected_square_parity : Prop :=
  ∀ {x y s p e q j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^55≤x+1 → p.Prime → x+1=p^e*q^2 →
    10*(x+1).factorization p≤(y+1).factorization p → y+1=(x+1)*p^j →
    2*(y-x)=x*(x+1)*(x+2)*s →
    (Even j → ¬IsSquare (2*s)) ∧ (Odd j → ¬IsSquare (2*s*p))

def match_two_structure : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^58≤x+1 →
    p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m → p≤q →
    p^e≤q^m ∧ 2^23<q ∧ 10*(x+1).factorization p≤(y+1).factorization p ∧
      (∃ j : ℕ, y+1=(x+1)*p^j) ∧
      (m=1 ∨ (m=2 ∧ x+1<2^200 ∧ p^e<2^11))

def match_two_order_200 : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^200≤x+1 →
    p.Prime → q.Prime → 0<e → 0<m → x+1=p^e*q^m → p≤q →
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^48*s<q ∧ y+1=(x+1)*p^j ∧ 2*j∣Nat.gcd x.totient (x+2).totient ∧
      ∀ k : ℕ, 0<k → p^(2*k) ≡ 1 [MOD q] →
        j<k ∧ q≤(s-2)*p^(k-j)+2 ∧ (x+1)^2*q<2*p^k

def match_signed_order : Prop :=
  ∀ {x y i k w j N B : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → x+k=N*B →
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    (2^79*B^5≤x+1 ∨ 2^211≤x+1 ∧ B≤P) →
    (∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d) ∧ (∀ d : ℕ, ¬N∣w^d+1) ∧ 2*j∣N.totient

def match_orbit_totient : Prop :=
  ∀ {x y w j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^79≤x+1 → y+1=(x+1)*w^j →
    2*j∣Nat.gcd x.totient (x+2).totient

def match_orbit_layer : Prop :=
  ∀ {x y i k w j ℓ a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → ℓ.Prime → 0<a → ℓ^a∣j →
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    ∃ D : ℕ, D∣x+k ∧ x+1<2^79*(ℓ*D)^5 ∧ (2^211≤x+1 → P<ℓ*D) ∧
      ∀ p : ℕ, p.Prime → p∣D → ℓ^a∣p-1

def match_orbit_witness : Prop :=
  ∀ {x y i k w j ℓ a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → 2^122≤x+1 → ℓ.Prime → 0<a → ℓ^a∣j →
    ∃ r : ℕ, r.Prime ∧ r∣x+k ∧ ℓ^a∣r-1

def match_orbit_support : Prop :=
  ∀ {x y i k w j M : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → 2^122≤x+1 → M∣x+k →
    (∀ r : ℕ, r.Prime → r∣x+k → r∣M) → (4∣x+k → 4∣M) →
    (∀ d : ℕ, w^d ≡ 1 [MOD M] ↔ j∣d) ∧ (∀ d : ℕ, ¬M∣w^d+1) ∧ 2*j∣M.totient

def match_orbit_radical : Prop :=
  ∀ {x y i k w j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → 2^122≤x+1 →
    let M := (x+k).gcd (Nat.lcm 4 ((x+k).primeFactors.prod id))
    orderOf (w:ZMod M)=j ∧ (∀ d : ℕ, ¬M∣w^d+1) ∧ 2*j∣M.totient

def match_two_orbits : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^122≤x+1 → p.Prime → q.Prime → 0<e →
    x+1=p^e*q^m → p^e≤q^m →
    let L := x.gcd (Nat.lcm 4 (x.primeFactors.prod id))
    let R := (x+2).gcd (Nat.lcm 4 ((x+2).primeFactors.prod id))
    let j := orderOf (p:ZMod L)
    y+1=(x+1)*p^j ∧ orderOf (p:ZMod R)=j ∧
      2*j∣Nat.gcd L.totient R.totient ∧
      (∀ d : ℕ, ¬L∣p^d+1 ∧ ¬R∣p^d+1) ∧
      j∣Nat.gcd (x.primeFactors.lcm (fun r => r-1))
        ((x+2).primeFactors.lcm (fun r => r-1))

def match_orbit_primitive : Prop :=
  ∀ {x y i k w j ℓ a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → i<3 → k<3 → (i+1=k ∨ k+1=i) →
    y+i=(x+i)*w^j → 2^122≤x+1 → ℓ.Prime → 2<ℓ^a → ℓ^a∣j →
    ∃ r : ℕ, r.Prime ∧ r∣x+k ∧ ℓ^a∣orderOf (w:ZMod r) ∧ orderOf (w:ZMod r)∣j

def match_orbit_pair : Prop :=
  ∀ {x y w ℓ a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^122≤x+1 → y+1=(x+1)*w^(ℓ^a) →
    ℓ.Prime → 2<ℓ^a →
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r∣x ∧ t∣x+2 ∧ r≠t ∧
      orderOf (w:ZMod r)=ℓ^a ∧ orderOf (w:ZMod t)=ℓ^a

def match_orbit_cyclotomic : Prop :=
  ∀ {x y w ℓ a : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^122≤x+1 → y+1=(x+1)*w^(ℓ^(a+1)) →
    ℓ.Prime → 2<ℓ^(a+1) →
    let C := (w^(ℓ^(a+1))-1)/(w^(ℓ^a)-1)
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r≠t ∧ r∣x ∧ t∣x+2 ∧ r*t∣C

def match_shared_triples : Prop :=
  ∀ {x y V : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1=(x+1)*V →
    (∀ r : ℕ, r.Prime → r∣x+1 → r∣V) →
    (∀ r : ℕ, r.Prime → r∣y+1 → 3≤(y+1).factorization r) → x+1<2^40

def match_repeated_gap : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^40≤x+1 →
    (∀ r : ℕ, r.Prime → r∣y+1 → 2≤(y+1).factorization r) → s<3*(x+1)

def match_prime_gap : Prop :=
  ∀ {x y p j s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^j → 2*(y-x)=x*(x+1)*(x+2)*s →
    (x+1<2^200 → 2^23≤s) ∧ (x+1<2^307 → 2^18≤s) ∧
    3*2^72≤y ∧ 5^11*(x+2)≤y

def match_prime_neutral : Prop :=
  ∀ {x y p j : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^j →
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1

def match_prime_cofactor : Prop :=
  ∀ {x y p j e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → y+1=(x+1)*p^j → x+1=p^e*q^m → m=1

def match_two_40 : Prop :=
  ∀ {x y p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^40≤x+1 → p.Prime → q.Prime → 0<e → 0<m →
    x+1=p^e*q^m → p≤q →
    m=1 ∧ p^e<q ∧ (x+1)^4<2^59*q^5 ∧ 2^20<q ∧ ∃ j : ℕ, y+1=(x+1)*p^j

def match_two_unique_40 : Prop :=
  ∀ {x y z p e q m : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → 2^40≤x+1 → p.Prime → q.Prime → 0<e → 0<m →
    x+1=p^e*q^m → y=z

def match_excess_weighted : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^25≤x+1 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    (x+1)^83 < 2^9038*E^125*P^33 ∧ s^39*(x+1)^11 < 2^3608*E^39*P^13

def match_excess_split : Prop :=
  ∀ {x y s g : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    g∣E → g∣P → s*g≤128*E ∨ (x+1)^2*g≤3*E*s^3

def match_excess_dichotomy : Prop :=
  ∀ {x y s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^49≤x+1 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    3*s≤128*E ∨ (x+1)^2≤E*s^3

def match_excess_small_factor : Prop :=
  ∀ {x y s B : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    0<B → B≤51 → 2^217*B^3≤x+1 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    s*B<3^7*E

def match_weighted_short : Prop :=
  ∀ {x y p e L k A b : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → x+1=p^e*L →
    0<b → b≤(p^e)^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)] →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    let T := P/p^(P.factorization p)
    2^1455*(A*F)^18*T^6≤(x+1)^5 →
    ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3

def match_weighted_near : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    let T := P/p^(P.factorization p)
    (x+1)^5<2^1455*(c^2*F)^18*T^6 ∨ (x+1)^2<2^158*((t+1)*c^2)^5

def match_weighted_near_bounded : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) → t<2^84 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    let T := P/p^(P.factorization p)
    (x+1)^5<2^1455*(c^2*F)^18*T^6

def match_strict_short : Prop :=
  ∀ {x y p e L k A b : ℕ} {a : ℤ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → x+1=p^e*L →
    0<b → b≤(p^e)^2 → -(A:ℤ)<a → a≤A → (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)] →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    A*F≤51 → 2^217*(A*F)^3≤x+1 →
    ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3

def match_strict_near : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    c^2*F≤51 → x+1<2^217*(c^2*F)^3 ∨ (x+1)^2<2^158*((t+1)*c^2)^5

def match_strict_near_bounded : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) → t<2^55 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    c^2*F≤51 → x+1<2^217*(c^2*F)^3

def match_weighted_away : Prop :=
  ∀ {x y p e L k t c : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e → 0<c →
    x+1=p^e*L → (L=t*p^k+c ∨ L+c=t*p^k) → t<2^84 → 2^1455*c^36≤(x+1)^5 →
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧ 10*(x+1).factorization q ≤ (y+1).factorization q

def match_strict_away : Prop :=
  ∀ {x y p e L k t : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 0<e →
    x+1=p^e*L → (L=t*p^k+1 ∨ L+1=t*p^k) → t<2^55 → 2^217≤x+1 →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    (∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧ 10*(x+1).factorization q < (y+1).factorization q) ∧
    (2^235≤x+1 → 52≤F)

def match_thirteen_excess : Prop :=
  ∀ {x y B : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 0<B → y+1∣B*(x+1)^13 → (x+1)^8<2^2280*B^25

def match_thirteen_jump : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^285≤x+1 →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 13*(x+1).factorization p < (y+1).factorization p

def match_concentrated_thirteen : Prop :=
  ∀ {x y p : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime →
    let E := (y+1)/Nat.gcd (y+1) ((x+1)^10)
    let F := E/p^(E.factorization p)
    2^2280*F^25≤(x+1)^8 → 13*(x+1).factorization p < (y+1).factorization p

def match_shared_unique : Prop :=
  ∀ {x y z H D : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → 3≤H →
    let X := x+1
    let P := fun w : ℕ => ∏ q ∈ X.primeFactors.filter
      (fun q => 10*X.factorization q ≤ (w+1).factorization q), q^(X.factorization q)
    let E := fun w : ℕ => (w+1)/Nat.gcd (w+1) (X^10)
    H∣P y → H∣P z → D∣E y → D∣E z →
    let F := E y/D
    let T := P y/H
    (2^100*F≤H^10 ∨ 2^5338*F^54≤X ∨ 2^1320*F^15*T^4≤X) → y=z

def match_concentrated_unique : Prop :=
  ∀ {x y z p : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → p.Prime → p∣x+1 →
    10*(x+1).factorization p≤(y+1).factorization p →
    10*(x+1).factorization p≤(z+1).factorization p →
    let X := x+1
    let H := p^(X.factorization p)
    let test := fun w : ℕ =>
      let E := (w+1)/Nat.gcd (w+1) (X^10)
      let F := E/p^(E.factorization p)
      let P := ∏ q ∈ X.primeFactors.filter
        (fun q => 10*X.factorization q ≤ (w+1).factorization q), q^(X.factorization q)
      let T := P/H
      2^100*F≤H^10 ∨ 2^5338*F^54≤X ∨ 2^1320*F^15*T^4≤X
    test y → test z → y=z

def match_simple_step : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    let L := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=1 ∧ (y+1).factorization p=2), p
    x+1<2^311*(S^2*L)^5

def match_double_step : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    let D := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=2 ∧ (y+1).factorization p=2), p
    let L := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=1 ∧ (y+1).factorization p=2), p
    x+1<2^58*(S^2*D*L)^2

def match_double_product : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    let D := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=2 ∧ (y+1).factorization p=2), p
    x+1<2^70*(S^2*D)^2

def match_low_neutral : Prop :=
  ∀ {x y V : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → y+1=(x+1)*V →
    let L := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=1 ∧ (y+1).factorization p=2), p
    (2^70≤x+1 ∨ 2^58*L^2≤x+1) →
    ∃ r : ℕ, r.Prime ∧ r∣x+1 ∧ ¬r∣V ∧
      (x+1).factorization r=(y+1).factorization r ∧ (y+1).factorization r≤2

def match_simple_high : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    P^7<1155^7*S^2 ∧ P^4<2^53*S

def match_simple_product_327 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    x+1<2^327*S^10

def match_simple_neutral_327 : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^327≤x+1 →
    ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1

def mixed_simple_cofactor : Prop :=
  ∀ {x y p j W : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 2≤j →
    y+1=(x+1)*(p^j*W) →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    let U := ∏ p ∈ W.primeFactors.filter (fun p => W.factorization p=1), p
    x+1<2^311*(S^2*U)^5

def mixed_simple_neutral : Prop :=
  ∀ {x y p j W : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 2≤j →
    y+1=(x+1)*(p^j*W) →
    let U := ∏ p ∈ W.primeFactors.filter (fun p => W.factorization p=1), p
    2^311*U^5≤x+1 →
    ∃ r : ℕ, r.Prime ∧ ¬r∣p^j*W ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1

def mixed_gap_cofactor : Prop :=
  ∀ {x y p j W s : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 2≤j →
    y+1=(x+1)*(p^j*W) → 2*(y-x)=x*(x+1)*(x+2)*s → 2^25≤x+1 →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    let U := ∏ p ∈ W.primeFactors.filter (fun p => W.factorization p=1), p
    let L := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => (x+1).factorization p=1 ∧ (y+1).factorization p=2), p
    let P := ∏ p ∈ (x+1).primeFactors.filter
      (fun p => 10*(x+1).factorization p ≤ (y+1).factorization p), p^((x+1).factorization p)
    S=1 → L∣U ∧ (x+1)^5<2^1553*L^23 ∧ s^5<2^122*L^2 ∧ s<2^38 ∧ P<1155

def mixed_odd_step : Prop :=
  ∀ {x y p j W : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → p.Prime → 2≤j →
    y+1=(x+1)*(p^j*W) → 2^311≤x+1 →
    let S := ∏ p ∈ (y+1).primeFactors.filter (fun p => (y+1).factorization p=1), p
    S=1 → ∃ r : ℕ, r.Prime ∧ r≠p ∧ r≠2 ∧ (x+1).factorization r=1 ∧
      (y+1).factorization r=2 ∧ W.factorization r=1

def match_proper_factor : Prop :=
  ∀ {x y i k z w : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    i<3 → k<3 → (i+1=k ∨ k+1=i) → y+i=(x+i)*(z*w) → 1<z → 1<w →
    ¬z ≡ 1 [MOD x+k] ∧ ¬x+k∣z+1

def match_mixed_first : Prop :=
  ∀ {x y i k p j W : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    i<3 → k<3 → (i+1=k ∨ k+1=i) → y+i=(x+i)*(p^j*W) → 1<p → 1<W →
    p^j*W ≡ 1 [MOD x+k] ∧
    (∀ d : ℕ, d<j → ¬p^d*W ≡ 1 [MOD x+k] ∧ ¬x+k∣p^d*W+1) ∧
    (∀ d : ℕ, 0<d → d≤j → ¬p^d ≡ 1 [MOD x+k] ∧ ¬x+k∣p^d+1)

def match_factor_residue : Prop :=
  ∀ {x y i k s A B C : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    i<3 → k<3 → (i+1=k ∨ k+1=i) → y+i=(x+i)*(A*C) → 0<A → 0<B → 1<C →
    A≠B → A.Coprime B → (A ≡ B [MOD x+k] ∨ x+k∣A+B) → x+k<5*s*B^2

def match_mixed_period : Prop :=
  ∀ {x y i l s p j W k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    i<3 → l<3 → (i+1=l ∨ l+1=i) → y+i=(x+i)*(p^j*W) → 1<p → 0<j → 1<W →
    p.Coprime W → 0<k → (p^k ≡ 1 [MOD x+l] ∨ x+l∣p^k+1) → x+l<5*s*(W^(k/j))^2

def match_joint_period : Prop :=
  ∀ {x y p j W k s : ℕ}, x<y → (∀ i<3, x+i∣y+i) → 2*(y-x)=x*(x+1)*(x+2)*s →
    y+1=(x+1)*(p^j*W) → 1<p → 0<j → 1<W → p.Coprime W → 0<k →
    (p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) →
    (x+1)^2≤2*(s+2)*W^(k/j)+3

def match_joint_long : Prop :=
  ∀ {x y p j W k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    y+1=(x+1)*(p^j*W) → 1<p → 0<j → 1<W → p.Coprime W → 0<k →
    (p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) → x+1<W^(k/j)

def match_divisor_spacing : Prop :=
  ∀ {x y V u v : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    y+1=(x+1)*V → u∣V → v∣V → u<v → v<V →
    ¬u ≡ v [MOD x.lcm (x+2)] ∧ ¬x.lcm (x+2)∣u+v

def match_divisor_product : Prop :=
  ∀ {x y V a b : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    y+1=(x+1)*V → a∣V → b∣V → 1<a → b<V →
    (a*b ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣a*b+1) → a*b=V

def match_short_power : Prop :=
  ∀ {x y V p j k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    y+1=(x+1)*V → 1<p → p^j∣V → p^j<V → 0<k → k≤2*j →
    (p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) → p^k=V

def match_double_period : Prop :=
  ∀ {x y p j W k : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    y+1=(x+1)*(p^j*W) → 1<p → 0<j → 1<W → p.Coprime W → 0<k →
    (p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) → 2*j<k

def match_common_divisor : Prop :=
  ∀ {x y z V W d : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → x<z → (∀ i<3, (x+i).primeFactors=(z+i).primeFactors) →
    (∀ i<3, x+i∣z+i) → 2^80≤x+1 →
    y+1=(x+1)*V → z+1=(x+1)*W → d∣V → d∣W → 2*(x+1)≤7*d → y=z

def match_carrier : Prop :=
  ∀ {x y V : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) → 2^80≤x+1 →
    (x+1).primeFactors.card≤3 → y+1=(x+1)*V →
    ∃ p ∈ (x+1).primeFactors, ∃ j : ℕ, p^j∣V ∧ x+1<2*p^j

def match_three_fiber : Prop :=
  ∀ {x : ℕ}, 2^80≤x+1 → (x+1).primeFactors.card≤3 → ∀ S : Finset ℕ,
    (∀ y∈S, x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i)) → S.card≤(x+1).primeFactors.card

def match_center_steps : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      10*(x+1).factorization p ≤ (y+1).factorization p ∧
      (2^47≤x+1 → 10*(x+1).factorization p < (y+1).factorization p) ∧
      (2^85≤x+1 → 11*(x+1).factorization p < (y+1).factorization p) ∧
      (2^606≤x+1 → 14*(x+1).factorization p < (y+1).factorization p) ∧
      (2^4398≤x+1 → 15*(x+1).factorization p < (y+1).factorization p)

def endpoint_jumps : Prop :=
  ∀ {x y : ℕ}, x<y → (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    (∀ i<3, x+i∣y+i) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x ∧ q∣x+2 ∧
      (if 2^22000≤x+1 then 11 else if 2^905≤x+1 then 10 else
        if 2^394≤x+1 then 9 else if 2^128≤x+1 then 8 else 7) *
        x.factorization p < y.factorization p ∧
      (if 2^22000≤x+1 then 11 else if 2^905≤x+1 then 10 else
        if 2^394≤x+1 then 9 else if 2^128≤x+1 then 8 else 7) *
        (x+2).factorization q < (y+2).factorization q

def SquareRate.rational_cap : Prop :=
  ∀ {x y a b : ℕ}, (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) →
    x+1∣y+1 → 0<b → 5*b≤a → (y+1)^b∣(x+1)^(a+b) →
    (((38134087880:ℕ):ℝ)*a+((42625745960:ℕ):ℝ)*b:ℝ)*log ((y:ℝ)+1) ≤
      (((137167930090:ℕ):ℝ)*a+((42625745960:ℕ):ℝ)*b:ℝ)*log ((x:ℝ)+1)+((1061770668200:ℕ):ℝ)*a

end MatchReference
