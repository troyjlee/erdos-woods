import SpectralAccount

/-!
# Accounting for an exchange with a known scalar presentation
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v a b : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}
  {W : Set (AbsoluteValue E ℝ)}

namespace Paid
open Exchange
variable {T : Scene E X ι} {q : X → ι → ℕ} {S : Set X} {M : Matrix ι ι E}

theorem around {F : Recipe (blank E X) (packets E q)}
    {G : Recipe (packets E (displaced T q S)) (blank E X)}
    (hf : Ticket P c F n u) (hg : Ticket P c G k v)
    (J : Process T (next T q S) (join (join (voidOrder X) F.input) G.input)
      (join G.output (join (voidOrder X) F.output)))
    (hj : ∀ w ∈ W, J.Bounded w a) :
    Paid P c W T (next T q S) (n+k) a
      (tally q (Cost.form c) - tally (displaced T q S) (Cost.form c) + (u+v)) := by
  refine ⟨Recipe.ofProcess J,?_,?_,?_,hj,?_⟩
  · intro f b hb h
    simp only [Recipe.inputs_ofProcess,tally_join,tally_void,zero_add,Nat.cast_add,add_mul]
    exact add_le_add (hf.inputs f b hb h) (hg.inputs f b hb h)
  · simp only [Recipe.inputs_ofProcess,tally_join,tally_void,zero_add,Nat.cast_add,add_mul]
    exact add_le_add hf.full hg.full
  · intro f b hb h
    simp only [Recipe.outputs_ofProcess,tally_join,tally_void,zero_add,Nat.cast_add,add_mul]
    rw [add_comm]
    exact add_le_add (hf.outputs f b hb h) (hg.outputs f b hb h)
  · have ha := hf.arch
    have hb := hg.arch
    change tally (voidOrder X) _ + _ ≤ tally q _ + _ + _ at ha
    change tally (displaced T q S) _ + _ ≤ tally (voidOrder X) _ + _ + _ at hb
    simp only [Recipe.inputs_ofProcess,Recipe.outputs_ofProcess,tally_join,tally_void,zero_add]
    simp only [tally_void,zero_add,Recipe.inputs,Recipe.outputs] at ha hb
    linear_combination ha + hb

variable (hf : Sends P c E q n u) (hg : Receives P c E (displaced T q S) k v)
  (same : ∀ x ∈ S, T.rows x = M)
include hf hg same

theorem rise (R : X → Matrix ι ι E) (hR : ∀ x, R x * T.rows x = 1)
    (inside : ∀ x ∈ S, T.order x ≤ q x)
    (outside : ∀ x ∉ S, ∀ i k, q x i ≤ T.order x k)
    (hm : ∀ w ∈ W, Controls w M a) :
    Paid P c W T (next T q S) (n+k) (2^n*((a+1)*2^k))
      (tally q (Cost.form c) - tally (displaced T q S) (Cost.form c) + (u+v)) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact around hF hG (Exchange.raise T q S M F.process G.process R hR same inside outside)
    fun w hw => raise_bound T q S M R hR same inside outside
      (hF.absolute w) (hG.absolute w) (hm w hw)

theorem fall (R : Matrix ι ι E) (hR : M * R = 1)
    (inside : ∀ x ∈ S, q x ≤ T.order x)
    (outside : ∀ x ∉ S, ∀ i k, T.order x i ≤ q x k)
    (hm : ∀ w ∈ W, Controls w R a) :
    Paid P c W T (next T q S) (n+k) (2^n*((a+1)*2^k))
      (tally q (Cost.form c) - tally (displaced T q S) (Cost.form c) + (u+v)) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact around hF hG (Exchange.decrease T q S M F.process G.process R hR same inside outside)
    fun w hw => decrease_bound T q S M R hR same inside outside
      (hF.absolute w) (hG.absolute w) (hm w hw)

#print axioms rise
#print axioms fall
end Paid
end ErdosWoods.Comparison.Orders.Filtration
