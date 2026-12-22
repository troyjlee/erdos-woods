import RelativeRules
import SelectedAbsolute

/-!
# Lifting algebraic coefficients through degree one

In the relative prism, [x]+ξ[D x] has first coefficient zero. To
make this construction integral simultaneously at all places, multiply
each algebraic integer by the absolute discriminant. The valuation of
the discriminant dominates every complementary-parameter valuation,
from the exact contact formula in the absolute prism.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
variable {p : Nat.Primes} {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

def derivation (P : Prism p K) : OAI.NumberTheory.Beal.Jet p.val where
  D x := P.D x
  add x y := by
    rw [PadicComplex.coe_eq,map_add]
    simpa [PadicComplex.coe_eq] using! P.D_add x y
  mul x y := by
    rw [PadicComplex.coe_eq,map_mul]
    simpa [PadicComplex.coe_eq] using! P.D_mul x y

def liftScalar (P : Prism p K) (s : ℕ) (x : ℂ_[p]) : P.R :=
  P.teich s x + P.xi s * P.teich s (P.D x)

variable {P : Prism p K} (U : Descent.Dual P) (i : Slot p K)

theorem eval_lift {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hd : ‖P.D x‖ ≤ 1) :
    U.ev2 i (liftScalar P i.1 x) = ⟨x,0⟩ := by
  rw [liftScalar,map_add,map_mul]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,U.dualEv_teich i hx,U.dualEv_xi,U.dualEv_teich i hd]
    change x + 0 * P.D x = x
    ring
  rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul,U.dualEv_teich i hx,U.dualEv_xi,U.dualEv_teich i hd]
  change P.D x + (0 * P.D (P.D x) + -1 * P.D x) = 0
  ring

theorem correction_const {a : P.R} {x : ℂ_[p]} (ha : U.ev2 i a = ⟨x,0⟩) :
    correction U i a = P.ev i (P.coeta i) * P.D x := by
  rw [correction,← U.fst_dualEv i a,ha]
  simp

theorem ev_const {a : P.R} {x : ℂ_[p]} (ha : U.ev2 i a = ⟨x,0⟩) :
    P.ev i a = x := by rw [← U.fst_dualEv i a,ha]; rfl

theorem correction_jbound {a : P.R} {x : PadicAlgCl p} {c d δ : ℝ}
    (ha : U.ev2 i a = ⟨(x:ℂ_[p]),0⟩) (h : JBound x c d)
    (hz : VExact p.val (P.ev i (P.coeta i)) δ) :
    VBound p.val (correction U i a) (δ+d) := by
  rw [correction_const U i ha]
  exact hz.bound.mul (h.der (derivation P))

variable {Q : Prism p E} (V : Descent.Dual Q)
open scoped Classical

theorem discr_bound (Q : Prism p E) (i : Slot p E) :
    ‖(discr E:ℂ_[p])‖ ≤ ‖Q.ev i (Q.coeta i)‖ := by
  obtain ⟨s,σ⟩ := i
  have l : ∀ τ : E →+* ℂ_[p], 0 ≤ -Real.log ‖Q.ev (s,τ) (Q.coeta (s,τ))‖ :=
    fun _ => neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (Q.norm_ev_le_one ..))
  have h := single_le_sum (s:=univ) (fun τ _ => l τ) (mem_univ σ)
  rw [Descent.contact_discr Q σ s, neg_le_neg_iff] at h
  exact (Real.log_le_log_iff (norm_pos_iff.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E)))
    (norm_pos_iff.mpr (Q.ev_coeta_self _))).mp h

theorem integer_derivative (Q : Prism p E) (m : ℤ) : ‖Q.D m‖ ≤ 1 := by
  have h := (JBound.intCast (p:=p.val) m).der (derivation Q)
  simpa only [VBound,derivation,PadicComplex.coe_eq,map_intCast,neg_zero,Real.rpow_zero] using h

include V in
theorem cleared_derivative (i : Slot p E) (a : 𝓞 E) :
    ‖Q.D ((discr E:ℂ_[p]) * i.2 a)‖ ≤ 1 := by
  have h := integral_correction V i (Q.of a)
  rw [correction_const V i (V.dualEv_const i a),VBound,neg_zero,Real.rpow_zero,norm_mul] at h
  have ha := Fontaine.branch_norm i.2 a
  have hd : ‖(discr E:ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ..
  have h1 : ‖(discr E:ℂ_[p]) * Q.D (i.2 a)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (discr_bound Q i) (norm_nonneg _)).trans h
  have h2 : ‖i.2 a * Q.D (discr E:ℂ_[p])‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (integer_derivative Q _)
  have h3 := (Q.D_mul (discr E:ℂ_[p]) (i.2 a)).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans ha)
  have add {x y : ℂ_[p]} (hx : ‖x-y‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max (x-y) y).trans
      (max_le hx hy)
  exact add (add h3 h2) h1

#print axioms cleared_derivative
end ErdosWoods.Comparison.Orders.Relative
