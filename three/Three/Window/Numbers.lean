import Three.Threshold.Lower

/-!
# Constants for the refined local window

The 16-coordinate polynomial and the rebalanced 1729099 reciprocal
samples work. The normalized box width is based on ε = 1/197868.
The degree cost in the rule and the degree available to the polynomial
differ by the recovered 999999ε/1000000.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Window
variable {L d : ℝ} {p n : ℕ}

def e : ℝ := 1/197868
def price : ℝ := 999999/296186769 - 728905/100000*e
def gamma : ℝ := 96126358 * (394811/38500000) / 296186769 + 1000101/1000000*e
def credit : ℝ := gamma + 999999/1000000*e
def power (L : ℝ) := ⌊L/296186769⌋₊

theorem e_pos : 0 < e := by unfold e;norm_num

theorem price_pos : 0 < price := by unfold price e; norm_num

theorem charge_pos (low : 99999/100000 ≤ d) :
    21/100*e < d*price-gamma-1001/1000*e := by
  have t := mul_le_mul_of_nonneg_right low price_pos.le
  unfold price gamma e at *
  linarith only [t]

theorem charge_small (up : d ≤ 1) : d*price < 1 := by
  have t := mul_le_mul_of_nonneg_right up price_pos.le
  unfold price e at *
  linarith only [t]

theorem charge_nonneg (low : 99999/100000 ≤ d) : 0 ≤ d*price :=
  mul_nonneg (by linarith only [low]) price_pos.le

theorem power_le (big : 1152921504606846976 ≤ L) : (power L:ℝ) ≤ L/296186769 :=
  Nat.floor_le (by linarith only [big])

theorem available (big : 1152921504606846976 ≤ L) :
    (428884/100000*e)*L + (0*e)*L + (price+30002/10000*e)*L < 999999 * (power L:ℝ) := by
  have t := Nat.lt_floor_add_one (L/296186769)
  unfold power price e
  linarith only [t,big]

theorem degree_room (big : 1152921504606846976 ≤ L) :
    296183775 * (power L:ℝ) + (20001/10000*e)*L < L := by
  unfold e
  linarith only [power_le big,big]

theorem ordinary (big : 1152921504606846976 ≤ L) (pp : 0 < p)
    (tiny : (n:ℝ) < (20001/10000*e)*L*p) :
    ((power L * (296183775*p) + n : ℕ):ℝ) < L*p := by
  have u := mul_lt_mul_of_pos_right (degree_room big) (by exact_mod_cast pp : (0:ℝ) < p)
  push_cast
  linarith only [tiny,u]

theorem weighted (big : 1152921504606846976 ≤ L)
    (tiny : (n:ℝ) < (20001/10000*e)*L*p) :
    ((power L * (96126358*p*394811) + n*38500000 : ℕ):ℝ) < credit*L*p*38500000 := by
  have u := mul_le_mul_of_nonneg_right (power_le big) (Nat.cast_nonneg (α:=ℝ) p)
  unfold credit gamma
  push_cast
  linarith only [u,tiny]

theorem order_room (big : 1152921504606846976 ≤ L) (pp : 0 < p) :
    ⌊(428884/100000*e)*L*p⌋₊ + ⌊(0*e)*L*p⌋₊ + ⌊(price+30002/10000*e)*L*p⌋₊ < power L * (999999*p) := by
  have lp : 0 < L := by linarith only [big]
  have ep := e_pos
  have pr := price_pos
  have a := Nat.floor_le (by positivity : (0:ℝ) ≤ (428884/100000*e)*L*p)
  have b := Nat.floor_le (by positivity : (0:ℝ) ≤ (0*e)*L*p)
  have c := Nat.floor_le (by positivity : (0:ℝ) ≤ (price+30002/10000*e)*L*p)
  have u := mul_lt_mul_of_pos_right (available big) (by exact_mod_cast pp : (0:ℝ) < p)
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [a,b,c,u]

open Simultaneous
open Threshold (Below Above Dominated)
variable {R F : Type*} [CommRing R] [Field F]
variable {E : Tests R} {τ : Size R} {φ : R →+* F}

def Admitted (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (U : R) : Prop :=
  Below E.deg (L*p) U ∧ Below τ (credit*L*p*38500000) U ∧
    ∃ A B C : R, U = A+B+C ∧
      Below E.deg (L*p) A ∧ Below E.deg (L*p) B ∧ Below E.deg (L*p) C ∧
      Above E.grid ((428884/100000*e)*L*p) A ∧ Above E.origin ((0*e)*L*p) B ∧
      Above E.flag ((price+30002/10000*e)*L*p) C

def LowerTest (p : ℕ) (L : ℝ) (E : Tests R) (τ : Size R) (φ : R →+* F) : Prop :=
  ∃ A : R, φ A ≠ 0 ∧ ∀ G : R, Below E.deg ((20001/10000*e)*L*p) G → Admitted p L E τ (A*G)

theorem lower {A : R} {τ₀ : Size R} (w : Witness p E τ₀ φ A)
    (reprice : τ.le (96126358*p*394811) A) (big : 1152921504606846976 ≤ L) (pp : 0 < p)
    (dom : Dominated E.deg τ) : LowerTest p L E τ φ := by
  refine ⟨A^power L, by rw [map_pow]; exact pow_ne_zero _ w.alive,?_⟩
  rintro G ⟨n,bound,tiny⟩
  have lim := ordinary big pp tiny
  have terms := (w.terms.pow (power L)).mul (Pieces.small (E:=E) bound)
  rw [Nat.add_zero] at terms
  have cost := τ.mul (τ.pow reprice (power L)) (dom bound)
  obtain ⟨U,V,W,eq,u,v,z,gu,ov,fw⟩ := terms.separate (order_room big pp)
  exact ⟨⟨_,terms.cost,lim⟩,⟨_,cost,weighted big tiny⟩,U,V,W,eq,⟨_,u,lim⟩,
    ⟨_,v,lim⟩,⟨_,z,lim⟩,⟨_,gu,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,ov,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩,
    ⟨_,fw,by rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _⟩⟩

#print axioms lower
end ErdosWoods.Three.Window
