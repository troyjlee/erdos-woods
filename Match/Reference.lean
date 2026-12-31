import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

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
