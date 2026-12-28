import Three.Bridge.Adjust
import Three.Bridge.LowCurve

/-! # Quadratic numerators for the six short coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open Ambient Polynomial
open ErdosWoods.Three.Grouped (Slot)

variable {R K : Type} [CommRing R] [Field K] {w : Slot → ℕ} {u v : Fin 6 → R}

def pair (x : Slot → R) : Slot → R :=
  ![x 1 * x 2, x 0 * x 2, x 0 * x 1]

def values (f : R →+* K) (w : Slot → ℕ) (u : Fin 6 → R) : Axis → K[X]
  | .z i => X^2 * C (f (pair (coord w u) i))
  | .W => C (f (base u 2 * W w u))
  | .V => X * C (f (V w u))
  | .T => (X - C (f (base u 2 * W w u * V w u))) * C ((f (S₀ u ^ 10))⁻¹)
  | _ => 0

theorem degree_values (f : R →+* K) (w : Slot → ℕ) (u : Fin 6 → R) (i : Axis) :
    (values f w u i).natDegree ≤ 2 := by
  cases i <;> simp only [values,natDegree_C,natDegree_zero]
  all_goals first
    | decide
    | apply natDegree_mul_le.trans; simp only [natDegree_X_pow,natDegree_X,natDegree_X_sub_C,natDegree_C]; decide

theorem Fixed.eval_values (h : Fixed w u v) (f : R →+* K) (hb : 2 ≤ w 1)
    (hs : IsUnit (S₀ u)) (i : Axis) (hi : depth i = 1) :
    (values f w u i).eval (f (base v 2)) = f (base v 2) * f (site w v i) := by
  cases i with
  | z i =>
    have h0 : site w v (.z i) = base v 2 * pair (coord w u) i := by
      rw [← h.x]
      fin_cases i <;> rfl
    rw [h0,values,eval_mul,eval_pow,eval_X,eval_C,map_mul]
    ring
  | W =>
    change (values f w u .W).eval _ = _ * f (W w v)
    rw [values,eval_C,←map_mul,h.product hb]
  | V =>
    change (values f w u .V).eval _ = _ * f (V w v)
    rw [values,eval_mul,eval_X,eval_C,h.last]
  | T =>
    change (values f w u .T).eval _ = _ * f (T w v)
    have he : base v 2 - base u 2 * W w u * V w u =
        base v 2 * T w v * S₀ u ^ 10 := by
      rw [← h.product hb, ← h.last, ← h.s]
      linear_combination -(base v 2) * unit w v
    rw [values,eval_mul,eval_sub,eval_C,eval_C,eval_X,←map_sub,he,map_mul,
      mul_assoc, mul_inv_cancel₀ (((hs.pow 10).map f).ne_zero),mul_one,map_mul]
  | _ => simp [depth] at hi

end ErdosWoods.Three.Bridge.Fibre
