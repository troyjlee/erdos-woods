import OrdersWheel

/-!
# Both quadratic labels of the twelfth roots can be priced modulo twelve

The symmetric block uses the trace of a primitive twelfth root.
The sorted scalar rows use its cube. Each character value receives
exactly two of the four reduced residue classes.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {t : ℚ}
  (r : Radicals t K) (σ : Gal(K/ℚ))

def cubeSign : Bool := decide (σ (r.z^3) ≠ r.z^3)

def axis (hand : Bool) : Bool := if hand then cubeSign r σ else r.col σ

def progression (hand a b c : Bool) : ℕ :=
  if hand then residue false c (decide (a ≠ b)) else residue a b c

theorem progression_eq (hand a b c d e : Bool) :
    progression hand a b c = progression hand a d e ↔ b = d ∧ c = e := by
  cases hand <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem cube_sign (g : Gal(K/ℚ)) : g (r.z^3) = r.z^3 ∨ g (r.z^3) = -(r.z^3) := by
  have hs : (r.z^3)^2 = -1 := by rw [← pow_mul]; exact r.neg
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,hs,map_neg,map_one]

theorem cube_neg : -(r.z^3) ≠ r.z^3 := by
  intro h
  have he : (2:K) * r.z^3 = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact h
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (r.prim.ne_zero (by decide))) he

theorem cube_action (a b c : Bool) (τ : Gal(K/ℚ))
    (h : τ r.z = r.z ^ progression true a b c) :
    τ (r.z^3) = if a = b then r.z^3 else -(r.z^3) := by
  have hh : r.z^9 = -(r.z^3) := by
    rw [show 9 = 6+3 by rfl,pow_add,r.neg,neg_one_mul]
  rw [map_pow,h,←pow_mul]
  rcases eq_or_ne a b with he|he <;> cases c
  · simp [progression,residue,he]
  · simp [progression,residue,he,show r.z^15 = r.z^3 by
      rw [show 15 = 12+3 by rfl,pow_add,r.prim.pow_eq_one,one_mul]]
  · simp [progression,residue,he,show r.z^33 = -(r.z^3) by
      rw [show 33 = 12+12+9 by rfl,pow_add,pow_add,r.prim.pow_eq_one,one_mul,one_mul,hh]]
  · simp [progression,residue,he,show r.z^21 = -(r.z^3) by
      rw [show 21 = 12+9 by rfl,pow_add,r.prim.pow_eq_one,one_mul,hh]]

theorem cube_residue {a b c : Bool} (ha : cubeSign r σ = a) (τ : Gal(K/ℚ))
    (h : τ r.z = r.z ^ progression true a b c) :
    cubeSign r (σ⁻¹ * τ) = b := by
  have eq : (σ⁻¹ * τ) (r.z^3) = r.z^3 ↔ τ (r.z^3) = σ (r.z^3) := by
    rw [← σ.injective.eq_iff,← AlgEquiv.mul_apply,← mul_assoc,mul_inv_cancel,one_mul]
  have hs := cube_action r a b c τ h
  unfold cubeSign at ha ⊢
  rcases cube_sign r σ with he|he <;> cases a <;> cases b <;>
    simp only [ne_eq,eq,hs,he] at ha ⊢ <;> simp [cube_neg r,(cube_neg r).symm] at ha ⊢

variable [IsGalois ℚ K]
theorem frob_axis (hand : Bool) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ b c : Bool,
      v.resPrime.val % 12 = progression hand (axis r σ hand) b c →
        axis r (σ⁻¹ * frob v) hand = b := by
  cases hand
  · exact frob_class r σ
  filter_upwards [frob_power r] with v h
  intro b c hc
  exact cube_residue r σ rfl (frob v) (h.trans (congrArg (r.z ^ ·) hc))

#print axioms frob_axis
end ErdosWoods.Comparison.Orders.Discount
