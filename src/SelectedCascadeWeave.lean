import SelectedCascadeFaint
/-! Linear expressions in known readings and strictly attenuated pending rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open ProbeCalculus Sensor Profile Filter
namespace Ledger
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.I → Type} {A : ∀ k : L.ι, Env (X k.1)}
  {I : Sector} {W : World L.series} {x : W.Val (fun k => X k.1)}
  {u : ℝ → ℝ} {a b : Raw L X} {q r : L.I → L.B} {d e : ℝ}


theorem amplify_mul (q r : L.I → L.B) (a : Raw L X) :
    amplify L (q*r) a = amplify L q (amplify L r a) := by
  funext i k
  exact mul_assoc ..

theorem amplify_add (q : L.I → L.B) (a b : Raw L X) :
    amplify L q (a+b) = amplify L q a + amplify L q b := by
  funext i k
  exact mul_add ..

theorem add_amplify (q r : L.I → L.B) (a : Raw L X) :
    amplify L (q+r) a = amplify L q a + amplify L r a := by
  funext i k
  exact add_mul ..

theorem amplify_zero (a : Raw L X) : amplify L 0 a = 0 := by
  funext i k
  exact zero_mul _

variable {J : Type}

inductive Weave (free : Raw L X → Prop) (z : J → Raw L X) (s : Finset J) : Raw L X → Prop
| zero : Weave free z s 0
| ready {x : _} : free x → Weave free z s x
| add {x y : _} : Weave free z s x → Weave free z s y → Weave free z s (x+y)
| use (i : J) {c : _} : i ∈ s → Faint L c → Weave free z s (amplify L c (z i))

namespace Weave

variable {z : J → Raw L X} {s t : Finset J} {free : Raw L X → Prop}
    (safe : ∀ {x q}, free x → Faint L q → free (amplify L q x))

include safe in
theorem scale (h : Weave free z s a) (hq : Faint L q) : Weave free z s (amplify L q a) := by
  induction h with
  | zero =>
    rw [show amplify L q (0 : Raw L X) = 0 by funext i k; exact mul_zero _]
    exact .zero

  | ready h => exact .ready (safe h hq)
  | add _ _ ih ik => rw [amplify_add]; exact .add ih ik
  | use i hi hc =>
    rw [←amplify_mul]
    exact .use i hi (hq.mul hc)

theorem sum {ι : Type} {u : Finset ι} {f : ι → Raw L X}
    (h : ∀ i ∈ u, Weave free z s (f i)) :
    Weave free z s (∑ i ∈ u, f i) := sum_induction _ _ (fun _ _ => add) zero h

theorem split {i : J} (h : Weave free z (insert i s) a) :
    ∃ c w, Faint L c ∧ Weave free z s w ∧ a = amplify L c (z i) + w := by
  induction h with
  | zero => exact ⟨0,0,.zero,.zero,by rw [amplify_zero,zero_add]⟩
  | ready h => exact ⟨0,_,.zero,.ready h,by rw [amplify_zero,zero_add]⟩
  | add _ _ ih ik =>
    obtain ⟨c,w,hc,hw,he⟩ := ih
    obtain ⟨d,y,hd,hy,hf⟩ := ik
    exact ⟨c+d,w+y,hc.add hd,hw.add hy,by rw [he,hf,add_amplify]; abel⟩
  | use j hj hc =>
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨_,0,hc,.zero,(add_zero _).symm⟩
    exact ⟨0,_,.zero,.use j hj hc,by rw [amplify_zero,zero_add]⟩

end Weave
#print axioms Weave.split
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
