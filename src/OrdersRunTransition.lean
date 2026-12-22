import OrdersUpdate

/-!
# Simultaneous decoding and production of all new digits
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

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q}
  (C : ∀ i, Implementation (x i))
  (P : Operation K D s χ) (N : ∀ i, Implementation (P.extend (x i)))
  (S : Cells K s χ) (w : χ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
  (M : μ → Mark K α s) (O : ν → Output.Request K (α × b))
  {d e H : ℝ}


variable (hm : ∀ i, (N i).matrix = (C i).matrix)
  (hc : ∀ i, (N i).table = (C i).table)
  (hx : ∀ i, P.enabled (x i))
  (hS : S.Covers w he P) (hB : P.Below S w he κ t)
  (h₀ : 0 ≤ d) (hd : 3^s.height * d ≤ t) (hH : t ≤ H)

include hm hc hx hS hB h₀ hd hH

def transition :
    Transition P.place κ t d P.r (original C P N) (revised C P N)
      (firstCircuit C P N) (secondCircuit C P N)
      (shared C P N O (P.additional S w he M) t H) where
  labels _ j := (P.reg j).labels
  uniform := P.place.intValuation_exists_uniformizer
  active := P.active S w he M hS hB
    (le_trans le_self_add (le_trans le_self_add
      (next_le C P N (P.additional S w he M) O t H)))
  sep i := separate C P N i (hx i)
  nonzero j := Nat.cast_ne_zero.mpr (P.reg j).pos.ne'
  coord i := (C i).matrix
  left i := (combines C (index_map G) i).pull (prior _ _)
  right i := by
    rw [←hm i]
    exact (combines N (augmented P G q b) i).pull (recent _)
  table i := (C i).table
  old_table i := (combined_table C (index_map G) i).pull (prior _ _)
  new_table i := by
    rw [←hc i]
    exact (combined_table N (augmented P G q b) i).pull (recent _)
  old_bg i := ⟨H,hH,prior_bg C P N _ O t H i⟩
  new_bg i := ⟨H,hH,next_bg C P N _ O t H i⟩
  bottom := h₀
  scale := hd

/-- One extension gives a complete shadow-comparison certificate. -/
def step (hε : 0 ≤ e) (hs : Shift P.place κ e P.r M)
    (ho : ∀ i, (O i).level ≤ d) (hp : ∀ i, (O i).m = 0 ∨ ∃ n, (O i).m ∣ D^n) :
    Step P.place κ t d e P.r (original C P N) (revised C P N)
      (firstCircuit C P N) (secondCircuit C P N)
      (base C (index_map G) H) (assay C (index_map G) M O t H)
      (base N (augmented P G q b) H)
      (assay N (augmented P G q b) (P.additional S w he M) O t H)
      M O where
  move := transition C P N S w he M O hm hc hx hS hB h₀ hd hH
  separate z y h := funext fun a =>
    P.extends_injective (x a) (z.1.1.1 a,z.1.2 a) (y.1.1.1 a,y.1.2 a) (h a)
  time := hε
  shift := hs
  permits i := by
    rcases hp i with h|⟨n,hn⟩
    · exact ⟨(P.permits (n:=0) (one_dvd (D^0))).1, Or.inl h⟩
    · exact P.permits hn
  height := ho
  target := by
    rw [assay,map_add,map_add,marks_pull,Output.pull_requests]
    rfl
  keeps := (P.contains_old S w he M (revised C P N) t).trans
    (le_trans le_self_add (le_trans le_self_add (next_le C P N _ O t H)))
  asks := le_trans le_add_self (le_trans le_self_add (next_le C P N _ O t H))
  pays := le_add_self

#print axioms step
end Implementation
end ErdosWoods.Comparison.Orders.Tree
