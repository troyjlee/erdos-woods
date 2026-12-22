import SpectralSettings

/-!
# Compatibility and exact orders for the marked columns
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

structure Relevant (c : Board E F → Board E F → ℝ) : Prop where
  column : ∀ x y, c x y ≠ 0 → r.col x.1 = r.col y.1
  same : ∀ x y, c x y ≠ 0 → r.shade x.1 = r.shade y.1 → x.1 = y.1

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

variable {c : Board E F → Board E F → ℝ}

theorem supported (hc : r.Relevant F c) : (V.schedule r F).Supported c := hc.column

theorem selected {x : Board E F} (hx : x ∈ (V.extension r F).core) {u : Class E s}
    (hu : (V.design r F).mask u ((V.extension r F).site x)) :
    r.shade x.1 = r.shade u.1 ∧ ((V.schedule r F).tag x = u ↔ x.1 = u.1) := by
  refine ⟨((r.pointsAt A F).correct x hx).1.symm.trans hu.1,
    fun h => congrArg Prod.fst h,fun h => Prod.ext h ?_⟩
  change code F (r.col x.1,x.2) = u.2
  rw [h,r.core_code A F hx]
  exact hu.2

theorem compatible (hc : r.Relevant F c) : (V.design r F).Compatible c := by
  intro x hx y hy e u ax ay
  have h := V.selected r F hx ax
  have k := V.selected r F hy ay
  have hh : x.1 = y.1 := by
    have he := h.1.trans k.1.symm
    by_cases hxy : c x y = 0
    · exact (hc.same y x (by simpa [hxy] using e) he.symm).symm
    · exact hc.same x y hxy he
  rw [h.2,k.2,hh]

def trace := V.B.common A t F C

theorem center_eq (x : Board E F) : (V.schedule r F).base x + (V.schedule r F).mean x =
    2*m*V.trace F x.2 := by
  change 2*m*C*V.B.principal x.2.val.lo + 2*m*A.step t x.2.val.lo =
    2*m*(A.step t x.2.val.lo + C*V.B.principal x.2.val.lo)
  ring

theorem final_eq (x : Board E F) (i : Rows (2*m)) :
    (V.schedule r F).list m m x i =
      F.offset (V.trace F) (2*m) (r.cellLabel F x.1 x.2) +
        i.val * F.main (r.cellLabel F x.1 x.2) := by
  rw [Schedule.last,Layout.offset,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h := (V.schedule r F).enough x
  change _ = 2*m*V.trace F x.2 - m*(V.schedule r F).rate x + i.val*(V.schedule r F).rate x
  rw [← V.center_eq r F x,mul_comm m ((V.schedule r F).rate x)]
  omega

#print axioms compatible
#print axioms final_eq
end Settings
end ErdosWoods.Comparison.Orders.Radicals
