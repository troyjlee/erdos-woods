import OrdersC4Full

/-! # Availability of arbitrary markers at the end of a track -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}


namespace Book
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ) {ε : ℝ} (he : 0 ≤ ε)

omit [Nonempty X] [Finite X] [Fintype α] in
theorem access (x : α → Raw K b A q) (t : ℝ) {a : α} {z : χ}
    (h : B.Has a z) :
    (x a).line (S.leaf z) (S.label z) (S.physical w he z) t ≤
      marks x (B.family S w he) t := by
  obtain ⟨j,hj⟩ := h
  have h₁ : (B.entry j).1 = a := congrArg Prod.fst hj
  have h₂ : B.spot j = z := congrArg Prod.snd hj
  rw [←h₁,←h₂]
  exact Finset.single_le_sum
    (f:=fun i => (x (B.entry i).1).line (S.leaf (B.spot i)) (S.label (B.spot i))
      (S.physical w he (B.spot i)) t)
    (fun _ _ => zero_le) (Finset.mem_univ j)

theorem has_join (U : α → Book Unit χ) {a : α} {z : χ} (h : (U a).Has () z) :
    (join U).Has a z := by
  obtain ⟨i,hi⟩ := h
  have hz : (U a).spot i = z := congrArg Prod.snd hi
  exact ⟨⟨a,i⟩,Prod.ext rfl hz⟩

omit [Nonempty X] [Finite X] [Fintype α] in
theorem line (x : α → Raw K b A q) (t : ℝ) {a : α} {z : χ}
    (h : B.Has a z) :
    (x a).line (S.leaf z) (S.label z)
        (Circuit.markerBand ((S.band z).scale (exp (w z)) (exp_pos _)) (S.leaf z) he) t ≤
      marks x (B.family S w he) t :=
  B.access S w he x t h

end Book
end ErdosWoods.Comparison.Orders.Tree
