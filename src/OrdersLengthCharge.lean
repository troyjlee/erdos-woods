import OrdersLeafCount

/-!
# Comparison of digit entropy and nominal marker length

The difference between the two charges is additive over step lists.
At isolated residue visits it vanishes exactly.
-/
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

namespace Schedule.Cells
variable (S : Cells K s χ) (P : Operation K D s χ) (B : Book Unit χ)

def extra := (∑ j, P.length j) - S.amount P.cells

def excess (L : Steps K D s χ) := (L.map S.extra).sum

theorem excess_append (L R : Steps K D s χ) :
    S.excess (L ++ R) = S.excess L + S.excess R := by simp [excess]

theorem extra_nonneg (h : S.Paid P) : 0 ≤ S.extra P := sub_nonneg.mpr h

theorem account (L : Steps K D s χ) :
    B.length S + (∑ j, Schedule.length L j) = (Book.run L B).length S + S.excess L := by
  induction L generalizing B with
  | nil => simp [Book.run,excess,Schedule.length]
  | cons P L ih =>
    have h := ih (B.add P)
    rw [B.length_add,Fintype.card_unit,Nat.cast_one,one_mul] at h
    rw [Book.run, excess,List.map_cons,List.sum_cons,extra]
    change _ = _ + (_ + S.excess L)
    have he (j : s.Leaf) : Schedule.length (P::L) j = P.length j + Schedule.length L j := rfl
    simp only [he,Finset.sum_add_distrib]
    linarith only [h]

variable {p : ℕ} {ι : Type} [Fintype ι]

theorem extra_insert (β : Module.Basis r ℤ (𝓞 K)) (R : Sites K p ι)
    (hD : p.Coprime D) (j : s.Leaf) (cell : ι → χ) (F : Finset ι) (i : ι)
    (h : (S.band (cell i)).len = R.length i) :
    S.extra (R.insertStep β hD j cell F i) = 0 := by
  rw [extra, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ]
  · simp [amount,Operation.length,Sites.insertStep,R.entry_length,h]
  · intro k _ hk
    simp [Operation.length,Sites.insertStep,hk]

#print axioms account
#print axioms extra_insert
end Schedule.Cells
end ErdosWoods.Comparison.Orders.Tree
