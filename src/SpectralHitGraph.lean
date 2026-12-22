import SpectralHitsFlag

/-!
# Integral elimination witnesses in the graph matrix for one output row
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Lift
open Finset NumberField Real Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows Pairing rho)
open scoped Classical
variable {I β E : Type} [Fintype I] [Fintype β] [LinearOrder β]
  [Field E] [NumberField E] {N : β → ℕ} {Y : I → Column N → 𝓞 E}
  {q : I → ℕ} {o : Column N → ℕ} {M : β → Pairing (𝓞 E)} {d : 𝓞 E}
  (F : Lift Y q o M d) {j : β} {a : ℕ}

def padding (q : I → ℕ) (N : β → ℕ) : I ⊕ Column N → ℕ :=
  Sum.elim q (fun _ => 0)

def coeffs (Y : I → Column N → 𝓞 E) (w : I → 𝓞 E) (k : Column N) :
    I ⊕ Column N → 𝓞 E :=
  Sum.elim (-w) (fun l => if l = k then 0 else -through Y w l)

variable {k : Column N} {w : I → 𝓞 E}

omit [NumberField E] in
theorem Hits.support (h : Hits Y q k a w) {l : I ⊕ Column N}
    (hl : l ∉ Metric.predecessors I N (.inr k)) : coeffs Y w k l = 0 := by
  have hp := Metric.after_all I N k
  rcases l with i|l
  · exact (hl (hp.all i)).elim
  change (if l = k then 0 else -through Y w l) = 0
  split
  · rfl
  · next hn => rw [h.prior l hn (mt (hp.rows l).mpr hl),neg_zero]

variable [DecidableEq I]
omit [NumberField E] in
theorem Hits.eliminate (h : Hits Y q k a w)
    (l : I ⊕ Column N) (hl : padding q N l < a) :
    through Y w k * Metric.stack Y 1 (.inr k) l =
      ∑ j, coeffs Y w k j * Metric.stack Y 1 j l := by
  rw [Fintype.sum_sum_type]
  rcases l with i|l
  · change q i < a at hl
    simp [coeffs,Metric.stack,Matrix.one_apply,h.high i hl]
  · by_cases he : k = l
    · subst l
      simp [through,coeffs,Metric.stack,Matrix.one_apply]
    · simp [coeffs,Metric.stack,Matrix.one_apply,he,Ne.symm he,through]

#print axioms Hits.eliminate

end ErdosWoods.Comparison.Orders.Filtration.Lift
