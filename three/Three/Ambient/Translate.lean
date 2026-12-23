import Three.Ambient.Axes

/-!
# Translation of the variables by a Witt vector

All formulas use the first coordinate at length one and the first two
at length two. The integer weights are p times the project 11 weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Grouped (Slot)

open WittVector
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a b : Point p K} {P : RingAt K}

def value {S : Type} (a : Point p S) (j : Index) := (a j.val.1).coeff j.val.2

def atPoint (a : Point p K) : RingAt K →+* K := eval (value a)

def move (a : Point p K) (i : Axis) : WittVector p (RingAt K) :=
  WittVector.map (C : K →+* RingAt K) (a i) + point p K i

def translate (a : Point p K) : RingAt K →+* RingAt K :=
  (aeval (value (move a))).toRingHom

def translated (T : Finset Axis) (a : Point p K) : Order (RingAt K) :=
  pull (order K (onSet p T)) (translate a)

omit [Fact p.Prime] in
theorem atPoint_C (a : Point p K) (c : K) : atPoint a (C c) = c := eval_C _

omit [Fact p.Prime] in
theorem atPoint_X (a : Point p K) (j : Index) : atPoint a (X j) = value a j := eval_X _

theorem translate_C (a : Point p K) (c : K) : translate a (C c) = C c := aeval_C _ _

theorem translate_X (a : Point p K) (j : Index) : translate a (X j) = value (move a) j :=
  aeval_X _ _

theorem value_point (p : ℕ) (K : Type) [Field K] (j : Index) :
    value (point p K) j = X j := by
  rw [value,point,coeff_mk,dite_eq_left j.property]

theorem atPoint_truncate (a : Point p K) (i : Axis) :
    truncate (depth i) (WittVector.map (atPoint a) (point p K i)) = truncate (depth i) (a i) := by
  apply TruncatedWittVector.ext
  intro j
  rw [coeff_truncate,coeff_truncate,map_coeff,point,coeff_mk,dite_eq_left j.isLt,atPoint_X]
  rfl

theorem move_value (a b : Point p K) (j : Index) :
    atPoint b (value (move a) j) = value (a+b) j := by
  rcases j with ⟨⟨i,n⟩,h⟩
  change n < depth i at h
  let k : Fin (depth i) := ⟨n,h⟩
  change atPoint b ((move a i).coeff k.val) = (a i + b i).coeff k.val
  have e : WittVector.map (atPoint b) (WittVector.map (C : K →+* RingAt K) (a i)) = a i := by
    ext r
    rw [map_coeff,map_coeff,atPoint_C]
  rw [← map_coeff,← coeff_truncate _ k,← coeff_truncate (a i + b i) k,
    move,map_add,e,map_add,atPoint_truncate,map_add]

theorem translated_at (a b : Point p K) (P : RingAt K) :
    atPoint b (translate a P) = atPoint (a+b) P := by
  have e : (atPoint b).comp (translate a) = atPoint (a+b) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [RingHom.comp_apply,translate_C,atPoint_C,atPoint_C]
    intro j;rw [RingHom.comp_apply,translate_X,move_value,atPoint_X]
  exact DFunLike.congr_fun e P

omit [Fact p.Prime] in
theorem vanish_at {T : Finset Axis} (h : (order K (onSet p T)).ge 1 P)
    (z : ∀ i ∈ T, ∀ j < depth i, (a i).coeff j = 0) :
    atPoint a P = 0 := by
  rw [atPoint,eval_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have pos := h d hd
  have hit : ∃ j ∈ d.support, j.val.1 ∈ T := by
    by_contra! bad
    have e : Finsupp.weight (onSet p T) d = 0 := by
      rw [Finsupp.weight_apply,Finsupp.sum]
      exact Finset.sum_eq_zero fun j hj => by rw [onSet,ite_eq_right (bad j hj),smul_zero]
    omega
  obtain ⟨j,hj,ht⟩ := hit
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero hj
  rw [value,z _ ht _ j.property,zero_pow (Finsupp.mem_support_iff.mp hj)]

theorem vanishing {T : Finset Axis} (h : (translated T a).ge 1 P)
    (agree : ∀ i ∈ T, truncate (depth i) (b i) = truncate (depth i) (a i)) :
    atPoint b P = 0 := by
  have v : atPoint (b-a) (translate a P) = 0 := by
    apply vanish_at (T:=T) h
    intro i hi
    apply (mem_ker_truncate _ _).mp
    rw [RingHom.mem_ker,Pi.sub_apply,map_sub,agree i hi,sub_self]
  rwa [translated_at,add_sub_cancel] at v

theorem at_target {T : Finset Axis} (h : (translated T a).ge 1 P) : atPoint a P = 0 :=
  vanishing h fun _ _ => rfl

#print axioms vanishing
end ErdosWoods.Three.Ambient
