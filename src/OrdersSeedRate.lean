import OrdersSeed

/-! # Bound the initial alphabet entropy by its exact digit capacity -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}

theorem deck_card {V : Type} [Fintype V] (U : Deck V m) (hm : s.height ≤ m) (I : Sector) :
    I.mass * (∑ j : s.Leaf, log (Nat.card (∀ v, U.digits v j))) =
      Deck.Wires.capacity U I := by
  have h (j : s.Leaf) : log (Nat.card (∀ v, U.digits v j)) =
      ∑ v, (s.keys (U.k v) m j:ℝ) * log (Nat.card (U.F v)) := by
    rw [Nat.card_pi,Nat.cast_prod,Real.log_prod]
    · simp only [Deck.digits,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
    · exact fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [h]
  rw [Finset.sum_comm,Finset.mul_sum,Deck.Wires.capacity]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,← Nat.cast_sum,s.keys_sum hm,Deck.n,mul_assoc]

theorem rate_le (q : Direction η s I) (hm : s.height ≤ m) :
    (F.seed β R a ha q).rate ≤ I.mass * b * finrank ℚ K * width (v:=v) (D:=D) (m:=m) a := by
  let U := R.deck (F.widths a ha) m
  change _ ≤ I.mass * (F.widths a ha).b * finrank ℚ K * (F.widths a ha).width D v m
  rw [← R.capacity (F.widths a ha) m I (F.balanced a ha), ← deck_card _ hm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) I.mass_pos.le
  let z := F.seed β R a ha q
  have h : Set.range (z.signal.values j) ⊆ Set.range (F.signal β R a ha j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(fun i => x i j),rfl⟩
  apply Real.log_le_log (Nat.cast_pos.mpr
    ((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)))
  refine Nat.cast_le.mpr ((Set.ncard_le_ncard h (Set.finite_range _)).trans ?_)
  erw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans_eq (Set.ncard_univ _)

#print axioms rate_le
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
