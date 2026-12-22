import OrdersRunTransition

/-!
# A one-step inequality for the exact packet prices

The nominal increment is paid for by independently sampled digits.
Only the old markers enter the translation loss and frequency fee.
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

def chargeCells (P : Operation K D s χ) (S : Cells K s χ) (α b : Type)
    [Fintype α] [Fintype b] (I : Sector) (t : ℝ) :=
  Fintype.card α * (Fintype.card b * (I.mass * t * S.amount P.cells))


variable (hm : ∀ i, (N i).matrix = (C i).matrix)
  (hc : ∀ i, (N i).table = (C i).table)
  (hx : ∀ i, P.enabled (x i))
  (hS : S.Covers w he P) (hB : P.Below S w he κ t)
  (h₀ : 0 ≤ d) (hd : 3^s.height * d ≤ t) (hH : t ≤ H)

include hm hc hx hS hB h₀ hd hH

theorem operation_price (hε : 0 ≤ e) (hs : Shift P.place κ e P.r M)
    (ho : ∀ i, (O i).level ≤ d) (hp : ∀ i, (O i).m = 0 ∨ ∃ n, (O i).m ∣ D^n)
    (hk : 0 < κ) (hpaid : S.Paid P) (Z : System K) (a : ℝ) :
    value C M O Z t H a ≤
      value N (P.additional S w he M) O Z t H (a + chargeCells P S α b I t) +
        budget q b M e + (∑ i, (C i).loss H) + (∑ i, (N i).loss H) +
        κ * ((assay C (index_map G) M O t H).fee / P.place.place.weight) := by
  have ht : 0 ≤ t := (mul_nonneg (by positivity) h₀).trans hd
  have hH₀ := ht.trans hH
  have hc' : chargeCells P S α b I t ≤ Fintype.card α * P.price b I t := by
    unfold chargeCells Operation.price
    have hm := I.mass_pos
    have hsum := hpaid
    unfold Cells.Paid at hsum
    gcongr
  have h : value N (P.additional S w he M) O Z t H (a + chargeCells P S α b I t) =
      charge N (augmented P G q b) (P.additional S w he M) O Z t H
        (a + chargeCells P S α b I t) :=
    (charge_iso N (index_map (fun i => (G i).prod (P.env b q))) _ O
      (assemble_iso G (fun _ => P.env b q)) Z t H _).symm
  rw [h]
  have h₁ := step C P N S w he M O hm hc hx hS hB h₀ hd hH hε hs ho hp
  have h₂ := h₁.cold Z hk (base_taps _ _ _) (base_taps _ _ _)
    (assay_pure _ _ _ _ _ _) (assay_pure _ _ _ _ _ _)
    (fun L => combine_auxiliary _ _ L hH₀) (fun L => combine_auxiliary _ _ L hH₀)
    (fun L => P.total_price L.series q b α ht)
    a (a+chargeCells P S α b I t) 0 (by rw [add_sub_cancel_left,add_zero];exact hc')
  rw [add_zero] at h₂
  exact h₂

#print axioms operation_price
end Implementation
end ErdosWoods.Comparison.Orders.Tree
