import LocalRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Units congruent to one modulo four

If x² is a rational unit congruent to one modulo four, y = (x+1)/2
satisfies an integral equation y²−y = (x²−1)/4. Its linearization has
unit coefficient 2y−1 = x. Thus the first coefficient of x is integral
even at 2, which saves one power compared with extracting a general
square root.
-/

set_option autoImplicit false
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {t : ℚ}

theorem quadratic_integral (h : VBound p (y^2-y) 0) : VBound p y 0 := by
  by_cases hz : y = 0
  · rw [hz]; exact VBound.zero
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) hz
  rw [ha.bound_iff]
  by_contra! lt
  have hsq := ha.pow 2
  rw [Nat.cast_ofNat] at hsq
  have hv := hsq.sub_of_lt ha.bound (by linarith)
  linarith only [lt,hv.bound_iff.mp h]

theorem quadratic_jet (h : JBound (y^2-y) 0 0) (hu : VExact p (2*y-1) 0) :
    JBound y 0 0 := by
  have hv := quadratic_integral h.val
  refine ⟨hv,fun j => ?_⟩
  have h2 := (j.proxy hv).pow 2
  rw [mul_zero] at h2
  have d := ((h2.sub (j.proxy hv)).der_iff le_rfl).mp (h.der j)
  have hl := hu.coe
  apply hl.cancel_left
  rw [zero_add]
  apply d.congr
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_ofNat,map_one,Nat.cast_ofNat]
  norm_num
  ring

theorem square_unit (hx : VExact p x 0) (ht : x^2 = (t : PadicAlgCl p))
    (h4 : VBound p (((t-1)/4:ℚ) : PadicAlgCl p) 0) : JExact x 0 0 := by
  let y := (x+1)/2
  have eq : y^2-y = (((t-1)/4:ℚ) : PadicAlgCl p) := by
    unfold y
    push_cast
    rw [← ht]
    ring
  have hu : 2*y-1 = x := by
    unfold y
    ring
  have b : JBound (y^2-y) 0 0 := eq.symm ▸ integral_rat h4
  have hy := quadratic_jet b (hu.symm ▸ hx)
  have c := (JBound.natCast (p:=p) 2).mul hy
  rw [Nat.cast_ofNat,zero_add,min_self] at c
  have d := c.sub JExact.one.bound
  rw [hu] at d
  exact d.exact hx

theorem sixth_unit {u : PadicAlgCl p} (hv : VExact p u 0)
    (ht : u^12 = (t : PadicAlgCl p)) (h4 : VBound p (((t-1)/4:ℚ) : PadicAlgCl p) 0) :
    JExact u 0 (-(padicValNat p 6:ℝ)) := by
  have eq : (u^6)^2 = (t:PadicAlgCl p) := by rw [← pow_mul,← ht]
  have unit := hv.pow 6
  rw [mul_zero] at unit
  have h := square_unit unit eq h4
  have h' : JExact (u^6) 0 (0-0) := by rwa [sub_zero]
  simpa using h'.of_pow (VExact.natCast (p:=p) (by decide : 6 ≠ 0))

#print axioms sixth_unit
end ErdosWoods.Comparison.Orders.Local
