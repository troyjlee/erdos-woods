import Three.Threshold.Lower

/-!
# Constants for the refined local window

The 16-coordinate polynomial and the rebalanced 1729099 reciprocal
samples work. The normalized box width is based on ε = 1/77563.
The degree cost in the rule and the degree available to the polynomial
differ by the recovered 999999ε/1000000.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Window
variable {L d : ℝ} {p n : ℕ}

def e : ℝ := 1/77563
def price : ℝ := 999999/228989916 - 302250/100000*e
def gamma : ℝ := 75339933 * (394716/30100000) / 228989916 - 26336/1000000*e
def credit : ℝ := gamma + 999999/1000000*e
def power (L : ℝ) := ⌊L/228989916⌋₊

theorem e_pos : 0 < e := by unfold e;norm_num

theorem price_pos : 0 < price := by unfold price e; norm_num

theorem charge_pos (low : 99999/100000 ≤ d) :
    1/14*e < d*price-gamma-1000013/1000000*e := by
  have t := mul_le_mul_of_nonneg_right low price_pos.le
  unfold price gamma e at *
  linarith only [t]

theorem charge_small (up : d ≤ 1) : d*price < 1 := by
  have t := mul_le_mul_of_nonneg_right up price_pos.le
  unfold price e at *
  linarith only [t]

theorem charge_nonneg (low : 99999/100000 ≤ d) : 0 ≤ d*price :=
  mul_nonneg (by linarith only [low]) price_pos.le

theorem power_le (big : 1152921504606846976 ≤ L) : (power L:ℝ) ≤ L/228989916 :=
  Nat.floor_le (by linarith only [big])

theorem available (big : 1152921504606846976 ≤ L) :
    (195979/100000*e)*L + (0*e)*L + (price+10627/10000*e)*L < 999999 * (power L:ℝ) := by
  have t := Nat.lt_floor_add_one (L/228989916)
  unfold power price e
  linarith only [t,big]

theorem degree_room (big : 1152921504606846976 ≤ L) :
    228986778 * (power L:ℝ) + (10626/10000*e)*L < L := by
  unfold e
  linarith only [power_le big,big]

theorem ordinary (big : 1152921504606846976 ≤ L) (pp : 0 < p)
    (tiny : (n:ℝ) < (10626/10000*e)*L*p) :
    ((power L * (228986778*p) + n : ℕ):ℝ) < L*p := by
  have u := mul_lt_mul_of_pos_right (degree_room big) (by exact_mod_cast pp : (0:ℝ) < p)
  push_cast
  linarith only [tiny,u]

theorem weighted (big : 1152921504606846976 ≤ L)
    (tiny : (n:ℝ) < (973663/1000000*e)*L*p*30100000) :
    ((power L * (75339933*p*394716) + n : ℕ):ℝ) < credit*L*p*30100000 := by
  have u := mul_le_mul_of_nonneg_right (power_le big) (Nat.cast_nonneg (α:=ℝ) p)
  unfold credit gamma
  push_cast
  linarith only [u,tiny]

theorem order_room (big : 1152921504606846976 ≤ L) (pp : 0 < p) :
    ⌊(195979/100000*e)*L*p⌋₊ + ⌊(0*e)*L*p⌋₊ + ⌊(price+10627/10000*e)*L*p⌋₊ < power L * (999999*p) := by
  have lp : 0 < L := by linarith only [big]
  have ep := e_pos
  have pr := price_pos
  have a := Nat.floor_le (by positivity : (0:ℝ) ≤ (195979/100000*e)*L*p)
  have b := Nat.floor_le (by positivity : (0:ℝ) ≤ (0*e)*L*p)
  have c := Nat.floor_le (by positivity : (0:ℝ) ≤ (price+10627/10000*e)*L*p)
  have u := mul_lt_mul_of_pos_right (available big) (by exact_mod_cast pp : (0:ℝ) < p)
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [a,b,c,u]

open Simultaneous
open Threshold (Below Above Dominated)
variable {R F : Type*} [CommRing R] [Field F]
variable {E : Tests R} {τ : Size R} {φ : R →+* F}

def Admitted (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (U : R) : Prop :=
  Below E.deg (L*p) U ∧ Below τ (credit*L*p*30100000) U ∧
    ∃ A B C : R, U = A+B+C ∧
      Below E.deg (L*p) A ∧ Below E.deg (L*p) B ∧ Below E.deg (L*p) C ∧
      Above E.grid ((195979/100000*e)*L*p) A ∧ Above E.origin ((0*e)*L*p) B ∧
      Above E.flag ((price+10627/10000*e)*L*p) C

def LowerTest (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (φ : R →+* F) : Prop :=
  ∃ A : R, φ A ≠ 0 ∧ ∀ G : R, Below E.deg ((10626/10000*e)*L*p) G →
    Below E.deg (L*p) (A*G) ∧
      (Below τ (973663/1000000*e*L*p*30100000) G → Admitted p L E τ (A*G))

theorem lower {A : R} {τ₀ : Size R} (w : Witness p E τ₀ φ A)
    (reprice : τ.le (75339933*p*394716) A) (big : 1152921504606846976 ≤ L) (pp : 0 < p) :
    LowerTest p L E τ φ := by
  refine ⟨A^power L, by rw [map_pow]; exact pow_ne_zero _ w.alive,?_⟩
  rintro G ⟨n,bound,tiny⟩
  have lim := ordinary big pp tiny
  have terms := (w.terms.pow (power L)).mul (Pieces.small (E:=E) bound)
  rw [Nat.add_zero] at terms
  refine ⟨⟨_,terms.cost,lim⟩,?_⟩
  rintro ⟨m,hm,projections⟩
  have cost := τ.mul (τ.pow reprice (power L)) hm
  obtain ⟨U,V,W,eq,u,v,z,gu,ov,fw⟩ := terms.separate (order_room big pp)
  exact ⟨⟨_,terms.cost,lim⟩,⟨_,cost,weighted big projections⟩,U,V,W,eq,⟨_,u,lim⟩,
    ⟨_,v,lim⟩,⟨_,z,lim⟩,⟨_,gu,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,ov,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,fw,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩⟩

#print axioms lower
end ErdosWoods.Three.Window
