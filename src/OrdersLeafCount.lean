import OrdersCoordinateRead

/-! # Entropy growth of complete leaf alphabets -/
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


namespace Source
variable (x : Source K b q)

def entropy (j : s.Leaf) := log (Set.range (x.signal.values j)).ncard

omit [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] [Fintype b] in
theorem range_mono (x : Raw K b A q) {f : Y → X} (hf : E.Local A f) (j : s.Leaf) :
    (Set.range ((x.pull hf).values j)).ncard ≤ (Set.range (x.values j)).ncard :=
  Set.ncard_le_ncard (fun _ ⟨y,h⟩ => ⟨f y,h⟩) (Set.finite_range _)

theorem extend_card (P : Operation K D s χ) (j : s.Leaf) :
    (Set.range ((x.extend P).signal.values j)).ncard ≤
      (Set.range (x.signal.values j)).ncard * Fintype.card (P.reg j).Digit ^ Fintype.card b := by
  let T := Set.range (x.signal.values j)
  let f (y : T × (b → (P.reg j).Digit)) (i : b) := (P.reg j).store (y.1.val i) (y.2 i)
  have hr : Set.range ((x.extend P).signal.values j) ⊆ Set.range f := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(⟨x.signal.values j z.1,Set.mem_range_self _⟩,z.2 j),rfl⟩
  refine (Set.ncard_le_ncard hr (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fun,Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem extend_entropy (P : Operation K D s χ) (j : s.Leaf) :
    (x.extend P).entropy j ≤ x.entropy j + Fintype.card b * P.length j := by
  have hp : ∀ y : Source K b q, 0 < ((Set.range (y.signal.values j)).ncard:ℝ) :=
    fun y => Nat.cast_pos.mpr <| (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)
  have h := log_le_log (hp _) (Nat.cast_le.mpr (x.extend_card P j))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (hp x).ne' (by positivity),log_pow] at h
  exact h

theorem run_entropy (L : Steps K D s χ) (j : s.Leaf) :
    (run L x).entropy j ≤ x.entropy j + Fintype.card b * Schedule.length L j := by
  induction L generalizing x with
  | nil => simp [run,Schedule.length]
  | cons P L ih =>
    rw [run,Schedule.length,List.map_cons,List.sum_cons,mul_add,← add_assoc]
    exact (ih _).trans (add_le_add (x.extend_entropy P j) le_rfl)

def rate := I.mass * ∑ j, x.entropy j

theorem run_rate (L : Steps K D s χ) :
    (run L x).rate ≤ x.rate + I.mass * Fintype.card b * ∑ j, Schedule.length L j := by
  unfold rate
  rw [mul_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ I.mass_pos.le
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => x.run_entropy L j

theorem price_le (C : Implementation x.signal) : (Implementation.source C).leafPrice ≤ x.rate := by
  rw [rate,Finset.mul_sum,Raw.leafPrice]
  apply Finset.sum_le_sum
  intro j _
  rw [q.same_mass]
  apply mul_le_mul_of_nonneg_left _ I.mass_pos.le
  exact log_le_log (Nat.cast_pos.mpr <|
    (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _))
    (Nat.cast_le.mpr (range_mono x.signal Env.local_fst j))

#print axioms run_rate
#print axioms price_le
end Source
end ErdosWoods.Comparison.Orders.Tree
