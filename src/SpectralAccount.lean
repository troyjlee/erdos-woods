import SpectralImplement

/-!
# Recording the scalar and matrix costs of a change of flags

We track the scalar orders separately from the active space.
The change of basis depends on the embeddings, so its row bound
has its own parameter throughout the composition.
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

structure Account (P : Extension X Y ι K d Z) (c : X → X → ℝ)
    (W : Set (AbsoluteValue E ℝ)) (F : Recipe A B) (n : ℕ) (a u : ℝ) : Prop where
  inputs : ∀ f b, 0 ≤ b → (∀ a, P.Offered a → f a ≤ b) →
    F.inputs f ≤ (n:ℝ) * (Fintype.card ι * b)
  full : F.inputs P.charge ≤ (n:ℝ) * Fintype.card ι
  outputs : ∀ f b, 0 ≤ b → (∀ a, P.Pairable a → f a ≤ b) →
    F.outputs f ≤ (n:ℝ) * (Fintype.card ι * b)
  absolute : ∀ w ∈ W, F.Bounded w a
  arch : F.inputs (Cost.form c) ≤ F.outputs (Cost.form c) + u

namespace Account
variable {F : Recipe A B} {G : Recipe B C}

theorem serial (h : Account P c W F n a u) (g : Account P c W G k b v) :
    Account P c W (F.serial G) (n+k) (a*b) (u+v) where
  inputs f b hb hf := by
    rw [Recipe.inputs_serial,Nat.cast_add,add_mul]
    exact add_le_add (h.inputs f b hb hf) (g.inputs f b hb hf)
  full := by
    rw [Recipe.inputs_serial,Nat.cast_add,add_mul]
    exact add_le_add h.full g.full
  outputs f b hb hf := by
    rw [Recipe.outputs_serial,Nat.cast_add,add_mul]
    exact add_le_add (h.outputs f b hb hf) (g.outputs f b hb hf)
  absolute w hw := (h.absolute w hw).serial (g.absolute w hw)
  arch := by
    rw [Recipe.inputs_serial,Recipe.outputs_serial]
    linear_combination h.arch + g.arch

theorem all_inputs (h : Account P c W F n a u) (i : F.In) : P.Offered (fun x => F.input x i) := by
  let f (a : X → ℕ) := if P.Offered a then (0:ℝ) else 1
  have he := h.inputs f 0 le_rfl (fun a ha => by simp [f,ha])
  have hl : f (fun x => F.input x i) ≤ F.inputs f :=
    single_le_sum (f:=fun i => f (fun x => F.input x i))
      (by intro j _; unfold f; split <;> simp) (mem_univ i)
  by_contra hn
  exact (zero_lt_one (α:=ℝ)).not_ge (by simpa [f,hn] using hl.trans he)

theorem input_count (h : Account P c W F n a u) : Fintype.card F.In ≤ n * Fintype.card ι := by
  have hh := h.inputs (fun _ => 1) 1 zero_le_one (fun _ _ => le_rfl)
  simp [Recipe.inputs,tally] at hh
  exact_mod_cast hh

end Account

def Paid (P : Extension X Y ι K d Z) (c : X → X → ℝ)
    (W : Set (AbsoluteValue E ℝ)) (A : Scene E X α) (B : Scene E X β) (n : ℕ) (a u : ℝ) :=
  ∃ F : Recipe A B, Account P c W F n a u

namespace Paid

theorem serial (h : Paid P c W A B n a u) (g : Paid P c W B C k b v) :
    Paid P c W A C (n+k) (a*b) (u+v) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  exact ⟨_,hF.serial hG⟩

theorem idle : Paid P c W A A 0 1 0 := by
  refine ⟨Recipe.ofProcess (Process.idle A),?_⟩
  constructor
  · intros; simp
  · simp
  · intros; simp
  · exact fun _ _ => Move.bounded_identity _ _
  · simp

theorem start {q : X → ι → ℕ} (h : Sends P c E q n u) :
    Paid P c W (blank E X) (packets E q) n (2^n) (tally q (Cost.form c) + u) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,hF.inputs,hF.full,hF.outputs,fun w _ => hF.absolute w,?_⟩
  have hp := hF.arch
  change tally (voidOrder X) _ + _ ≤ tally q _ + _ + u at hp
  rw [tally_void,zero_add] at hp
  linarith

#print axioms serial
end Paid
end ErdosWoods.Comparison.Orders.Filtration
