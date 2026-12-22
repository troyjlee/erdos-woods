import SpectralChoose

/-!
# Joint bounds for compositions of scalar operations

A natural budget bounds both multiplicities and the base-two
exponent of the absolute row bound. A separate real budget keeps
the archimedean cost independent of the number of sink steps.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}

structure Ticket (P : Extension X Y ι K d Z) (c : X → X → ℝ)
    (F : Recipe A B) (n : ℕ) (u : ℝ) : Prop where
  inputs : ∀ f b, 0 ≤ b → (∀ a, P.Offered a → f a ≤ b) →
    F.inputs f ≤ (n:ℝ) * (Fintype.card ι * b)
  full : F.inputs P.charge ≤ (n:ℝ) * Fintype.card ι
  outputs : ∀ f b, 0 ≤ b → (∀ a, P.Pairable a → f a ≤ b) →
    F.outputs f ≤ (n:ℝ) * (Fintype.card ι * b)
  absolute : ∀ w : AbsoluteValue E ℝ, F.Bounded w (2^n)
  arch : tally A.order (Cost.form c) + F.inputs (Cost.form c) ≤
    tally B.order (Cost.form c) + F.outputs (Cost.form c) + u

namespace Ticket
variable {F : Recipe A B} {G : Recipe B C}

theorem serial (h : Ticket P c F n u) (g : Ticket P c G k v) :
    Ticket P c (F.serial G) (n+k) (u+v) where
  inputs f b hb hf := by
    rw [Recipe.inputs_serial,Nat.cast_add,add_mul]
    exact add_le_add (h.inputs f b hb hf) (g.inputs f b hb hf)
  full := by
    rw [Recipe.inputs_serial,Nat.cast_add,add_mul]
    exact add_le_add h.full g.full
  outputs f b hb hf := by
    rw [Recipe.outputs_serial,Nat.cast_add,add_mul]
    exact add_le_add (h.outputs f b hb hf) (g.outputs f b hb hf)
  absolute w := by
    rw [pow_add]
    exact (h.absolute w).serial (g.absolute w)
  arch := by
    rw [Recipe.inputs_serial,Recipe.outputs_serial]
    linear_combination h.arch + g.arch

theorem mono (h : Ticket P c F n u) (hn : n ≤ k) : Ticket P c F k u where
  inputs f b hb hf := (h.inputs f b hb hf).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn) (mul_nonneg (Nat.cast_nonneg _) hb))
  full := h.full.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  outputs f b hb hf := (h.outputs f b hb hf).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn) (mul_nonneg (Nat.cast_nonneg _) hb))
  absolute w := Controls.mono (h.absolute w)
    (pow_le_pow_right₀ (one_le_two (α:=ℝ)) hn)
  arch := h.arch

theorem all_inputs (h : Ticket P c F n u) (i : F.In) : P.Offered (fun x => F.input x i) := by
  let f (a : X → ℕ) := if P.Offered a then (0:ℝ) else 1
  have he := h.inputs f 0 le_rfl (fun a ha => by simp [f,ha])
  have hl : f (fun x => F.input x i) ≤ F.inputs f :=
    single_le_sum (f:=fun i => f (fun x => F.input x i))
      (by intro j _; unfold f; split <;> simp) (mem_univ i)
  by_contra hn
  exact (zero_lt_one (α:=ℝ)).not_ge (by simpa [f,hn] using hl.trans he)

theorem input_count (h : Ticket P c F n u) : Fintype.card F.In ≤ n * Fintype.card ι := by
  have hh := h.inputs (fun _ => 1) 1 zero_le_one (fun _ _ => le_rfl)
  simp [Recipe.inputs,tally] at hh
  exact_mod_cast hh

#print axioms serial
end Ticket
end ErdosWoods.Comparison.Orders.Filtration
