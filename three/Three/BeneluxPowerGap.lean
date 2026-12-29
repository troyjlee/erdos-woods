import Three.BeneluxPowerTangent
import Three.BeneluxCubeSecond
import Three.BeneluxOverlapPair

/-!
# Common exponents in two positions of a dividing triple

Two cubes are impossible for every start at least one thousand.
For smaller starts as well, any shared exponent forces a large gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Powers

private theorem base {x y i j a b n : ℕ} (lt : x<y)
    (l : y+i=(x+i)*a^n) (r : y+j=(x+j)*b^n) :
    1 < b ∧ (x+i)*a^n+(x+j)=(x+j)*b^n+(x+i) ∧ x*b^n ≤ 2*(y-x) := by
  have p : 1 < b^n := by
    by_contra! e
    have := Nat.mul_le_mul_left (x+j) e
    omega
  have high := Nat.mul_le_mul_left (x+j) (show 2≤b^n by omega)
  have low := Nat.mul_le_mul_right (b^n) (show x≤x+j by omega)
  refine ⟨?_, by omega, by omega⟩
  by_contra! e
  have := Nat.pow_le_pow_left e n
  rw [one_pow] at this
  omega

/-- The cubic obstruction does not require agreement of prime supports. -/
theorem no_two_cubes {x y i j a b : ℕ} (large : 1000 ≤ x) (lt : x < y)
    (ij : i < j) (hj : j < 3)
    (l : y+i=(x+i)*a^3) (r : y+j=(x+j)*b^3) : False := by
  obtain ⟨bp,eq,_⟩ := base lt l r
  have ba := strict (by omega : x+i<x+j) bp (by decide : 0<3) eq
  exact Cube.no_pair (by omega : 1000≤x+i) (by omega : x+i<x+j)
    (by omega) bp ba.le eq

private theorem odd_exponent {x y i j a b n : ℕ} (hx : 0 < x) (lt : x<y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (ij : i<j) (hj : j<3)
    (l : y+i=(x+i)*a^n) (r : y+j=(x+j)*b^n) : Odd n := by
  rcases Nat.even_or_odd n with ⟨k,h⟩|h
  · exfalso
    apply Overlap.positions hx lt same ij hj
    refine ⟨(x+i)*a^k*((x+j)*b^k), ?_⟩
    rw [l,r,h,pow_add,pow_add]
    ring
  exact h

theorem common_gap {x y i j a b n : ℕ} (hx : 4≤x) (lt : x<y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (ij : i<j) (hj : j<3) (hn : 1<n)
    (l : y+i=(x+i)*a^n) (r : y+j=(x+j)*b^n) :
    x^10 < 128*(y-x) ∧ (1000 ≤ x → x^11 < 64*(y-x)) := by
  have odd := odd_exponent (by omega) lt same ij hj l r
  obtain ⟨bp,eq,low⟩ := base lt l r
  by_cases e : n=3
  · subst n
    have s := Cube.second_spacing (by omega : 4≤x+i) (by omega : x+i<x+j)
      (by omega) bp eq
    have t : x^3 < 4*b := (Nat.pow_le_pow_left (by omega : x≤x+i) 3).trans_lt s
    refine ⟨?_,fun large => (no_two_cubes large lt ij hj l r).elim⟩
    linarith only [low, Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left t (by decide : 3≠0)) (by omega : 0<x)]
  have high : 5 ≤ n := by obtain ⟨k,hk⟩ := odd; omega
  have s := spacing (by omega : 4≤x+i) (by omega : x+i<x+j)
    (by omega) bp (by omega) odd eq
  have t : x^2 < 2*b := (Nat.pow_le_pow_left (by omega : x≤x+i) 2).trans_lt s
  have huge : x^11 < 64*(y-x) := by
    linarith only [low,Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by omega : 0<b) high),
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left t (by decide : 5≠0)) (by omega : 0<x)]
  refine ⟨?_,fun _ => huge⟩
  have cmp := Nat.pow_le_pow_right (by omega : 0<x) (by decide : 10≤11)
  omega

/-- In the indicated ranges for s, any two power exponents are coprime.
The third quotient can be arbitrary. -/
theorem coprime_exponents {x y i j a b m n s : ℕ} (hx : 4≤x) (lt : x<y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (ij : i<j) (hj : j<3)
    (l : y+i=(x+i)*a^m) (r : y+j=(x+j)*b^n)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (small : 128*s ≤ x^7 ∨ (1000 ≤ x ∧ 64*s ≤ x^8)) :
    m.Coprime n := by
  have mp : 0 < m := by
    by_contra! e
    rw [show m=0 by omega,pow_zero,mul_one] at l
    omega
  have pos := Nat.gcd_pos_of_pos_left n mp
  by_contra c
  have d : 1 < m.gcd n := by unfold Nat.Coprime at c; omega
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_left m n
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_right m n
  have e := common_gap hx lt same ij hj d (a:=a^t) (b:=b^u)
    (by rw [l,←pow_mul,mul_comm t,←ht]) (by rw [r,←pow_mul,mul_comm u,←hu])
  have p : (x+1)*(x+2) ≤ 2*x^2 := by nlinarith
  rcases small with h|⟨large,h⟩
  · have g := Nat.mul_le_mul_left x (Nat.mul_le_mul p h)
    linarith only [g,eq,e.1]
  have g := Nat.mul_le_mul_left x (Nat.mul_le_mul p h)
  linarith only [g,eq,e.2 large]

#print axioms no_two_cubes
#print axioms common_gap
#print axioms coprime_exponents
end ErdosWoods.Three.Benelux.Powers
