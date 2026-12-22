import RelativePlace
import LocalExtraction

/-!
# The oriented split coordinates of an evaluated mark

Keep the same formula at a pole by replacing both roots with their
inverses. When the flag moves, use the principal unit U/ω.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)

def localU := v.embedding (r.localRoot v)
def localZ := if v.resPrime.val ∣ q.b then (v.embedding r.z)⁻¹ else v.embedding r.z

theorem localU_pow : (r.localU v)^12 = (Local.orient v.resPrime.val q:PadicAlgCl v.resPrime) := by
  unfold localU localRoot Local.orient
  split_ifs <;> rw [← map_pow] <;> simp only [inv_pow,r.root,map_inv₀,map_ratCast,Rat.cast_inv]

theorem localZ_jet :
    JExact (r.localZ v) 0 (-Local.delta v.resPrime.val) := by
  have h := Local.z_jet r v.embedding
  rw [localZ]
  split
  · simpa using h.inv
  exact h

theorem localZ_pow : (r.localZ v)^12 = 1 := by
  have h : (v.embedding r.z)^12 = 1 := by rw [← map_pow,r.prim.pow_eq_one,map_one]
  rw [localZ]
  split <;> simp [inv_pow,h]

theorem measured_U (hq : q.Primitive) (he : 0 < q.z.factorization v.resPrime.val) :
    r.localU v = v.embedding r.U := by
  rw [localU,localRoot,ite_eq_right (denominator_unit hq v.resPrime.property he)]

theorem measured_Z (hq : q.Primitive) (he : 0 < q.z.factorization v.resPrime.val) :
    r.localZ v = v.embedding r.z := by
  rw [localZ,ite_eq_right (denominator_unit hq v.resPrime.property he)]

theorem embedded_eq (x : Slot) :
    r.embedded v x = row (r.localZ v ^ x.k)
      (r.localU v ^ x.k * x.direct (r.localU v ^ 12)) (x.reversed (r.localU v ^ 12)) := by
  by_cases h : v.resPrime.val ∣ q.b
  · ext j
    fin_cases j <;> simp [embedded,oriented,h,localU,localRoot,localZ,row,
      Slot.map_reversed,Slot.map_direct,inv_pow] <;> ring
  ext j
  fin_cases j <;> simp [embedded,oriented,h,localU,localRoot,localZ,row,mark,
    Slot.map_reversed,Slot.map_direct,← map_pow,r.root]

theorem embedded_unit (hq : q.Primitive) (he : 0 < q.z.factorization v.resPrime.val)
    (x : Slot) :
    r.embedded v x = row (v.embedding r.z ^ x.k)
      ((r.unitRoot v ^ x.k * v.embedding (r.nearest v)^x.k) *
        x.direct (r.unitRoot v ^ 12)) (x.reversed (r.unitRoot v ^ 12)) := by
  rw [r.embedded_eq,r.measured_U v hq he,r.measured_Z v hq he,← mul_pow,r.unitRoot_mul,
    r.unitRoot_pow,← map_pow v.embedding r.U 12,r.root,map_ratCast]

theorem prime_slot (b : Bool) (t : PadicAlgCl v.resPrime) :
    (Slot.mk (power b) 0).direct t = 1 ∧ (Slot.mk (power b) 0).reversed t = 1 := by
  have hc : (Slot.mk (power b) 0).coeff 0 = 1 := by cases b <;> decide
  simp [Slot.direct,Slot.reversed,Slot.evaluate,hc]

theorem embedded_first (b : Bool) :
    r.embedded v ⟨power b,0⟩ =
      row (r.localZ v ^ power b) (r.localU v ^ power b) 1 := by
  rw [r.embedded_eq]
  have h := prime_slot v b (r.localU v ^ 12)
  simp only [h.1,h.2,mul_one]

theorem first_unit (hq : q.Primitive) (he : 0 < q.z.factorization v.resPrime.val)
    (b : Bool) :
    r.embedded v ⟨power b,0⟩ =
      row (v.embedding r.z ^ power b)
        (r.unitRoot v ^ power b * v.embedding (r.nearest v) ^ power b) 1 := by
  rw [r.embedded_first,r.measured_U v hq he,r.measured_Z v hq he,← mul_pow,r.unitRoot_mul]

#print axioms embedded_eq
#print axioms first_unit
end ErdosWoods.Comparison.Orders.Radicals
