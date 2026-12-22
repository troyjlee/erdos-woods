import RelativeLower
import SelectedComparison
import SelectedTapped

/-!
# Passing the lower bound to every absolute lift

The relative input basis maps to the absolute inverse flag basis.
The shifted matrix is the one used by the window tests. Agreement at
both orders transfers the entire history and accounts for the different
of the two fields.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Descent Local Haar
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  {s : Size} {u : ℝ} {x : Slot} {b : Bool} {i n : ℕ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt (Row.ratio y j) v.resPrime u)

variable [IsGalois ℚ E]

def requests (s : Size) (u : ℝ) : List (OAI.NumberTheory.Beal.Jets.Slot v.resPrime E) :=
  expand r.coeff.val.toRingHom (r.period v s u).reverse

omit [IsGalois ℚ E] in
theorem requests_count (s : Size) (hu : 1 ≤ u)
    (k : OAI.NumberTheory.Beal.Jets.Slot v.resPrime E) :
    (r.requests v s u).count k ≤ 2 := by
  rw [requests,expand_count,List.count_reverse]
  exact packet_le_two _ _ _ hu _

omit [IsGalois ℚ E] in
theorem requests_index (s : Size) (hu : 1 ≤ u)
    {k : OAI.NumberTheory.Beal.Jets.Slot v.resPrime E}
    (hk : k ∈ r.requests v s u) : k.1 < 10 := by
  rw [← List.count_pos_iff,requests,expand_count,List.count_reverse,List.count_pos_iff] at hk
  exact packet_index s v.resPrime (r.branch (extend v.embedding)) hu
    (x:=restrictSlot r.coeff.val.toRingHom k) hk

theorem absolute_exists (hy : Row.Ready y s.cut) (hu : u ∈ Set.Ico (1:ℝ) v.resPrime.val) :
    ∃ M z g, Symmetric.History D.Q (r.tappedAt v D T s) (r.requests v s u) M z g ∧
      (r.lifts.degree:ℝ) * (r.rawSum v s u + Descent.correction E D.P (r.period v s u)) ≤ z := by
  obtain ⟨N,x,f,hx,hl⟩ := r.relative_exists v D T hy hu
  obtain ⟨M,g,H⟩ := r.tapped_history v D T hu.1 (List.reverse_perm _) hx
  refine ⟨M,_,g,H,?_⟩
  rw [correction_perm E D.P (List.reverse_perm (r.period v s u))]
  exact mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) (Nat.cast_nonneg _)

#print axioms absolute_exists
end ErdosWoods.Comparison.Orders.Radicals
