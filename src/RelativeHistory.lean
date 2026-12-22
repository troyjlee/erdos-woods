import OrdersHistory
import RelativeFirst

/-!
# Lower bounds for the actual pivot history

The product of the kernel basis and the pivot matrix gives a pair of
integral inputs. Their row is in every preceding first kernel. In the
current row it is exactly the pivot times the prescribed power of η.
This links the single- and double-layer calculations to the quantity
that enters the symmetric-power volume comparison.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Matrix OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {D : Slot p K → Pairing P.R} {L : List (Slot p K)}
  {T M A B : Pairing P.R} {i : Slot p K}

def output {R : Type} [CommRing R] (D : Pairing R) (a d : R) := D 0 0*a + D 0 1*d

def before (P : Prism p K) (D : Slot p K → Pairing P.R)
    (L : List (Slot p K)) (a d : P.R) : Prop :=
  ∀ j ∈ L, P.ev j (output (D j) a d) = 0

theorem factor_output (A : Pairing P.R) (h : D i * T = raise P i (L.count i) * M) :
    output (D i) ((T*A) 0 0) ((T*A) 1 0) = P.eta i^(L.count i) * (M*A) 0 0 := by
  have H : D i * (T*A) = raise P i (L.count i) * (M*A) := by
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
  calc
    _ = (D i * (T*A)) 0 0 := by
      symm
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      rfl
    _ = _ := by rw [H,raise,Matrix.diagonal_mul]; rfl

theorem before_pivot (h : KernelBasis P D L T) (A : Pairing P.R) :
    before P D L ((T*A) 0 0) ((T*A) 1 0) := by
  intro j hj
  obtain ⟨M,hm⟩ := h.factor j
  rw [factor_output A hm,map_mul,map_pow,(P.ker j _).mpr dvd_rfl,
    zero_pow (List.count_pos_iff.mpr hj).ne',zero_mul]

def bound (P : Prism p K) (D : Slot p K → Pairing P.R) (L : List (Slot p K))
    (i : Slot p K) (c : ℝ) : Prop :=
  ∀ a d y : P.R, before P D L a d →
    output (D i) a d = P.eta i ^ (L.count i) * y → VBound p.val (P.ev i y) c

def discount (i : Slot p K) (c : ℝ) : ℝ := c * Real.log p.val / p.val^i.1

theorem w_exact {a : P.R} {c : ℝ} (h : VExact p.val (P.ev i a) c) :
    P.w i a = discount i c := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [Prism.w,h,Real.log_rpow hp,neg_mul,neg_neg]
  rfl

theorem w_lower {a : P.R} {c : ℝ} (h : VBound p.val (P.ev i a) c) (hne : P.ev i a ≠ 0) :
    discount i c ≤ P.w i a := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hh := Real.log_le_log (norm_pos_iff.mpr hne) h
  rw [Real.log_rpow hp,neg_mul] at hh
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem pivot_lower (h : KernelBasis P D L T) (k : Pivot P D L T i M A B) {c z : ℝ}
    (hd : VExact p.val (P.ev i (D i).det) (2*z))
    (hb : bound P D L i (z+c)) :
    discount i c ≤ first P D i (M*A) := by
  have hl := w_lower (hb _ _ _ (before_pivot h A) (factor_output A k.factor)) k.x
  rw [first,depthShift,w_exact hd,le_sub_iff_add_le]
  convert hl using 1
  unfold discount
  ring

#print axioms pivot_lower
end ErdosWoods.Comparison.Orders.Relative
