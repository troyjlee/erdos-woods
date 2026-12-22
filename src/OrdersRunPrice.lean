import OrdersRecord

/-!
# Telescoping the positive-scale inequalities over a schedule

Arbitrarily large interleaving gaps suppress the translation losses.
The only other terms are the explicitly bounded shadow charges.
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

namespace Method
open Filter Implementation

variable (A₀ : Method β b s) (x : α → Source K b q)
  (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H ρ g : ℝ}
  (O : ν → Output.Request K (α × b)) (Z : System K)


def advance (L : Steps K D s χ) (x : α → Source K b q) :=
  fun i => Source.run L (x i)

def debit (H : ℝ) : Steps K D s χ → (α → Source K b q) → ℝ
  | [], _ => 0
  | P::L,x =>
    let y i := (x i).extend P
    A₀.waste x H + A₀.waste y H + debit H L y

theorem debit_bound {M : ℝ} (h : ∀ J : Steps K D s χ, J <+: L →
    A₀.waste (advance J x) H ≤ M) :
    A₀.debit H L x ≤ 2*L.length*M := by
  induction L generalizing x with
  | nil => simp [debit]
  | cons P L ih =>
    have h₁ : A₀.waste x H ≤ M := h [] ⟨P::L,rfl⟩
    let y i := (x i).extend P
    have h₂ : A₀.waste y H ≤ M := h [P] ⟨L,rfl⟩
    have h₃ := ih y fun J ⟨R,hR⟩ => h (P :: J) ⟨R, congrArg (P :: ·) hR⟩
    rw [debit,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem record_many (h₀ : 0 ≤ d) (hd : 3^s.height * d ≤ t) (hH : t ≤ H) (hp : 0 < ρ)
    (hx : ∀ i, (x i).Feeds L) (hpaid : ∀ P ∈ L, S.Paid P)
    (hprev : B.Before S L) (horder : L.Pairwise S.before) :
    ∀ᶠ g : ℝ in atTop, ∀ w : χ → ℝ, S.Spaced g w → (∀ P ∈ L, S.Covers w he P) →
      ∀ {ν : Type} [Fintype ν] (O : ν → Output.Request K (α × b)), names O D d →
        ∀ Z : System K,
          A₀.amount x B S w he O Z t H ≤
            A₀.amount (advance L x) (Book.run L B) S w he O Z t H +
              A₀.debit H L x + ρ := by
  induction L generalizing x B ρ with
  | nil =>
    refine Eventually.of_forall ?_
    intro g w _ _ ν _ O _ Z
    ·
      simp only [debit,add_zero]
      exact le_add_of_nonneg_right hp.le
  | cons P L ih =>
    have hh := List.pairwise_cons.mp horder
    have hs := A₀.record x B S he h₀ hd hH (half_pos hp)
      (fun i => (x i).feeds_head (hx i)) (hpaid P (by simp)) fun i => hprev i P (by simp)
    have ht := ih (fun i => (x i).extend P) (B.add P) (half_pos hp)
      (fun i => (x i).feeds_tail (hx i)) (fun Q hQ => hpaid Q (List.mem_cons_of_mem _ hQ))
      (B.before_tail S hprev hh.1) hh.2
    filter_upwards [hs,ht] with g h₁ h₂
    intro w hw hc ν _ O ho Z
    have hsmall := h₁ w hw (hc P (by simp)) O ho Z
    have hlarge := h₂ w hw (fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ)) O ho Z
    refine hsmall.trans ?_
    let y i := (x i).extend P
    change A₀.amount y (B.add P) S w he O Z t H + A₀.waste x H + A₀.waste y H + ρ/2 ≤
      A₀.amount (advance L y) (Book.run L (B.add P)) S w he O Z t H +
      (A₀.waste x H + A₀.waste y H + A₀.debit H L y) + ρ
    exact (add_le_add (add_le_add (add_le_add hlarge le_rfl) le_rfl) le_rfl).trans_eq
      (by dsimp only [y]; ring)

#print axioms record_many
end Method
end ErdosWoods.Comparison.Orders.Tree
