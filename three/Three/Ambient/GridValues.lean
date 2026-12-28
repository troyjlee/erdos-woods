import Three.Ambient.Coordinates

/-! # Transporting the equations of the graph to the translated variables -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Grouped (Slot)

open WittVector
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a b : Point p K} {P : RingAt K}

variable {R S : Type} [CommRing R] [CommRing S] {w : Slot → ℕ}

def eqMain (w : Slot → ℕ) (x : Point p R) :=
  norm (x .s) (x .y) - Q w (fun i => x (.x i))

def eqRepeat (w : Slot → ℕ) (x : Point p R) (j : Slot) :=
  cofactor w (fun i => x (.x i)) j ^ p - lo (x .W) * lo (x (.z j))

def eqUnit (x : Point p R) :=
  (lo (x .s)^10)^p * lo (x .T) + lo (x .W) * lo (x .V) - 1

structure OnGraph (w : Slot → ℕ) (x : Point p R) : Prop where
  main : eqMain w x = 0
  rep : ∀ j, eqRepeat w x j = 0
  unit : eqUnit x = 0

theorem main_map (w : Slot → ℕ) (x : Point p R) (f : R →+* S) :
    WittVector.map f (eqMain w x) = eqMain w (fun i => WittVector.map f (x i)) := by
  simp only [eqMain,Q,ErdosWoods.Three.Witt.norm_map,map_sub,map_prod,map_pow]

theorem repeat_map (w : Slot → ℕ) (x : Point p R) (f : R →+* S) :
    ∀ j, f (eqRepeat w x j) = eqRepeat w (fun i => WittVector.map f (x i)) j := by
  intro j
  simp only [eqRepeat,cofactor,Grouped.monomial,lo_map,map_sub,map_pow,map_prod,map_mul]

theorem unit_map (x : Point p R) (f : R →+* S) :
    f (eqUnit x) = eqUnit (fun i => WittVector.map f (x i)) := by
  simp only [eqUnit,lo_map,map_sub,map_pow,map_add,map_mul,map_one]

theorem constant (h : OnGraph w a) : OnGraph w (base a) := by
  constructor
  · rw [base_eq,← main_map,h.main,map_zero]
  · intro j; rw [base_eq,← repeat_map,h.rep,map_zero]
  rw [base_eq,← unit_map,h.unit,map_zero]
where
  base_eq : base a = fun i => WittVector.map (C : K →+* RingAt K) (a i) := rfl

variable [CharP K p]

theorem main_order (h : OnGraph w a) : Small (order K (standard p)) (eqMain w (shifted a)) := by
  have u := shifted_long a .y rfl
  have t := shifted_long a .s rfl
  have m : Close (order K (standard p)) (Q w (fun i => shifted a (.x i)))
      (Q w (fun i => base a (.x i))) :=
    Close.prod fun i _ => (shifted_long a (.x i) rfl).pow (w i)
  have d : Close (order K (standard p)) (eqMain w (shifted a)) (eqMain w (base a)) :=
    ((u.pow 3).sub (u.mul (t.pow 110))).sub m
  rwa [Close,(constant h).main,sub_zero] at d

theorem frob_diff {O : Order R} [CharP R p] {x y : WittVector p R} (h : Close O x y) :
    O.ge p (lo x^p - lo y^p) := by
  have t := O.pow (Small.low h) p
  rwa [map_sub,sub_pow_char,mul_one] at t

theorem diff_mul {O : Order R} {x y u v : R} {k : ℕ}
    (a : O.ge k (x-u)) (b : O.ge k (y-v)) : O.ge k (x*y-u*v) := by
  rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]
  exact O.add (O.mul a (O.trivial _)) (O.mono (O.mul (O.trivial _) b) (by omega))

theorem repeat_order (h : OnGraph w a) (j : Grouped.Slot) :
    (order K (standard p)).ge p (eqRepeat w (shifted a) j) := by
  let B (x : Point p (RingAt K)) := ∏ i : Slot, x (.x i)^(Grouped.remove w j i)
  have q : Close (order K (standard p)) (B (shifted a)) (B (base a)) :=
    Close.prod fun i _ => (shifted_long a (.x i) rfl).pow (Grouped.remove w j i)
  have d := (order K (standard p)).sub (frob_diff q) (diff_mul (shifted_short a .W rfl) (shifted_short a (.z j) rfl))
  rw [← sub_zero (eqRepeat w (shifted a) j),← (constant h).rep j]
  simp only [B,map_prod,map_pow] at d
  unfold eqRepeat cofactor Blocks.monomial
  rwa [sub_sub_sub_comm] at d

theorem unit_order (h : OnGraph w a) :
    (order K (standard p)).ge p (eqUnit (shifted a)) := by
  have x := diff_mul (frob_diff ((shifted_long a .s rfl).pow 10)) (shifted_short a .T rfl)
  simp only [map_pow] at x
  have y := diff_mul (shifted_short a .W rfl) (shifted_short a .V rfl)
  let O := order K (standard p)
  have d := O.add x y
  rw [← sub_zero (eqUnit (shifted a)),← (constant h).unit]
  unfold eqUnit
  convert d using 1
  ring

#print axioms main_order
#print axioms repeat_order
#print axioms unit_order
end ErdosWoods.Three.Ambient
