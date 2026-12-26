import Mathlib.Tactic.Linarith
import Three.Orders.Scaled
import Three.Simultaneous.Size
import Three.Witt.Ratios

/-! # Explicit homogenization of a bivariate polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open Polynomial Orders ErdosWoods.Three.Witt
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {P : K[X][Y]} {s u : R} {f : K →+* R}

/-- Cost of the monomial z^j u^i in powers of the common denominator. -/
def bill (p i j : ℕ) := 55*j + (56*p)*i

def CanClear (p n : ℕ) (P : K[X][Y]) : Prop :=
  ∀ i ∈ P.support, ∀ j ∈ (P.coeff i).support, bill p i j ≤ n

theorem first_bill (hp : 32768 ≤ p)
    (size : Bound (Count.Scaled.weight p) (Count.Scaled.limit p) P) :
    CanClear p (480673*p) P := by
  intro i hi j hj
  have a := size i (mem_support_iff.mp hi)
  have b := le_natDegree_of_mem_supp j hj
  have c := Nat.mul_le_mul_right i (show 56*p ≤ 55*Count.Scaled.weight p by
    unfold Count.Scaled.weight;omega)
  have d : 55*Count.Scaled.limit p ≤ 480673*p := by
    unfold Count.Scaled.limit Count.Scaled.weight
    have w := Nat.div_mul_le_self (56*p+54) 55
    have t := Nat.div_mul_le_self (37507500*p) 8539
    linarith only [w,t,hp]
  rw [Nat.mul_assoc 55] at c
  unfold bill
  omega

theorem rest_bill (size : Bound p (8541*p) P) :
    CanClear p (478296*p) P := by
  intro i hi j hj
  have a := size i (mem_support_iff.mp hi)
  have b := le_natDegree_of_mem_supp j hj
  rw [bill,Nat.mul_assoc]
  omega

theorem first_bill_fine (hp : 1073741824 ≤ p)
    (size : Bound (Count.Scaled.weight p) (Count.ScaledFine.limit p) P) :
    CanClear p (24031602*p) P := by
  intro i hi j hj
  have a := size i (mem_support_iff.mp hi)
  have b := le_natDegree_of_mem_supp j hj
  have c := Nat.mul_le_mul_right i (show 56*p ≤ 55*Count.Scaled.weight p by
    unfold Count.Scaled.weight; omega)
  have d : 55*Count.ScaledFine.limit p ≤ 24031602*p := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 426813)
    unfold Count.ScaledFine.limit Count.Scaled.weight
    have w := Nat.div_mul_le_self (56*p+54) 55
    have t := Nat.div_mul_le_self (93750375000*p) 426813
    linarith only [w, t, hp]
  rw [Nat.mul_assoc 55] at c
  unfold bill
  omega

theorem rest_bill_fine (size : Bound p (426815*p) P) :
    CanClear p (23901640*p) P := by
  intro i hi j hj
  have a := size i (mem_support_iff.mp hi)
  have b := le_natDegree_of_mem_supp j hj
  rw [bill, Nat.mul_assoc]
  omega

def cleared (p n : ℕ) (f : K →+* R) (s y u : R) (P : K[X][Y]) :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support,
    f ((P.coeff i).coeff j) * y^j * u^i * s^(n - bill p i j)

theorem pair_sum (f : K →+* R) (y u : R) (P : K[X][Y]) :
    pair f y u P = ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support,
      f ((P.coeff i).coeff j) * y^j * u^i := by
  unfold pair
  rw [Witt.eval₂RingHom_apply,eval₂_eq_sum,Polynomial.sum_def]
  apply sum_congr rfl
  intro i _
  rw [Witt.eval₂RingHom_apply,eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]

theorem mapped {S : Type*} [CommRing S] (ok : CanClear p n P)
    (f : K →+* R) (φ : R →+* S) {z v : S}
    (sy : φ y = φ s ^ 55 * z) (su : φ u = φ s ^ (56*p) * v) :
    φ (cleared p n f s y u P) = φ s ^ n * pair (φ.comp f) z v P := by
  rw [cleared,map_sum,pair_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have e : φ s ^ n = (φ s^55)^j * (φ s^(56*p))^i * φ s^(n-bill p i j) := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← bill,Nat.add_sub_of_le (ok i hi j hj)]
  rw [RingHom.comp_apply,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,sy,su,
    mul_pow,mul_pow,e]
  ring

theorem clear_degree {m : ℕ} (ok : CanClear p n P) (L : Size R) (base : ∀ t, L.le 0 (f t))
    (hs : L.le m s) (hy : L.le (55*m) y) (hu : L.le ((56*p)*m) u) :
    L.le (n*m) (cleared p n f s y u P) := by
  apply L.sum
  intro i hi
  apply L.sum
  intro j hj
  apply L.mono (L.mul (L.mul (L.mul (base _) (L.pow hy j)) (L.pow hu i)) (L.pow hs _))
  rw [Nat.zero_add,← Nat.mul_assoc j,← Nat.mul_assoc i,Nat.mul_comm j 55,
    Nat.mul_comm i (56*p),← Nat.add_mul,← Nat.add_mul,← bill,Nat.add_sub_of_le (ok i hi j hj)]

theorem at_constant {x : K} (e : atX x P = 1) (f : K →+* R) (v : R) :
    pair f (f x) v P = 1 := by
  have h : eval₂RingHom f (f x) = f.comp (evalRingHom x) := by
    ext a
    · simp only [RingHom.comp_apply,Witt.eval₂RingHom_apply,eval₂_C,coe_evalRingHom,eval_C]
    · simp only [RingHom.comp_apply,Witt.eval₂RingHom_apply,eval₂_X,coe_evalRingHom,eval_X]
  unfold pair
  rw [h,Witt.eval₂RingHom_apply,← eval₂_map,← Polynomial.coe_mapRingHom,← atX,e,eval₂_one]

#print axioms first_bill
#print axioms mapped
#print axioms at_constant
end ErdosWoods.Three.Simultaneous
