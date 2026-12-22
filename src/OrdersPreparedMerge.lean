import OrdersPrepared

/-!
# Gluing prepared packets at one multiplication gate
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}

open Real (exp log)
variable {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
variable {h ℓ R R₁ R₂ : ℝ} {m₀ : b → b → b → 𝓞 K}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {B : Env Y} {F : Env Z} {ha : a.η = η}
variable {x : (Shape.fork l r).Leaf → b → X → 𝓞 K}
variable {x₁ : Circuit K b (A.prod B) q₁} {x₂ : Circuit K b (A.prod F) q₂}

abbrev pad (b : Type) (R ℓ : ℝ) : b → ℝ := Shadow.wide (fun _ => R) ℓ

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z]
  [Nonempty Z] [Fintype d] [Fintype b] in
theorem merge_table (h₁ : x₁.SameTable m₀) (h₂ : x₂.SameTable m₀) {r₀ : b → ℝ}
    [Finite d] :
    (merge x₁ x₂ ha m₀ β r₀).SameTable m₀ := by
  apply SameTable.pull
  exact ⟨(h₁.pull _).pull _,(h₂.pull _).pull _,rfl⟩

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z]
  [Nonempty Z] [Fintype b] in
theorem merge_terminals
    (h₁ : ∀ j i w, x₁.terminal j i w = x (.inl j) i w.1)
    (h₂ : ∀ j i w, x₂.terminal j i w = x (.inr j) i w.1)
    {r₀ : b → ℝ} (j : (Shape.fork l r).Leaf) (i : b)
    (w : X × (Y × Z) × SectorTap.Box d r₀) :
    (merge x₁ x₂ ha m₀ β r₀).terminal j i w = x j i w.1 := by
  rw [merge,terminal_pull]
  rcases (show l.Leaf ⊕ r.Leaf from j) with k|k
  · simp only [terminal_pull,enter,terminal,Sum.elim_inl,Function.comp_apply]
    exact h₁ k i (w.1,w.2.1.1)
  · simp only [terminal_pull,enter,terminal,Sum.elim_inr,Function.comp_apply]
    exact h₂ k i (w.1,w.2.1.2)

theorem Prepared.join
    (h₁ : Prepared x₁ (fun j => x (.inl j)) β m₀ R ℓ R₁)
    (h₂ : Prepared x₂ (fun j => x (.inr j)) β m₀ R ℓ R₂)
    (hm : Growth β m₀ h) (hℓ : 0 ≤ ℓ) (hl : 0 ≤ R₁) (hr : 0 ≤ R₂)
    (hu : R₁+R₂+h ≤ R) (ha : a.η = η) :
    Prepared (merge x₁ x₂ ha m₀ β (pad b (R₁+R₂+h) ℓ)) x β m₀ R ℓ
      (R₁+R₂+h+3*ℓ) := by
  refine ⟨merge_table h₁.table h₂.table,merge_terminals h₁.terminals h₂.terminals,?_,?_⟩
  · intro z i k
    rw [show R₁+R₂+h+3*ℓ = R₁+R₂+h+ℓ+ℓ+ℓ by ring]
    exact SectorTap.Box.val_bound β z.2.2 i k
  · intro v κ L H hH
    obtain ⟨p,hp⟩ := h₁.uniform L hH
    obtain ⟨p',hp'⟩ := h₂.uniform L hH
    let r₀ : b → ℝ := fun _ => R₁+R₂+h
    have ht : 0 ≤ R₁+R₂+h := add_nonneg (add_nonneg hl hr) hm.1
    have hc : ∀ z, Short β (together x₁ x₂ m₀ z) (R₁+R₂+h) := by
      intro z
      apply hm.apply
      · rw [out_pull]
        exact h₁.short _
      · rw [out_pull]
        exact h₂.short _
    refine ⟨p+p'+Shadow.amount (Jets.output a) H (SectorTap.Box d (pad b (R₁+R₂+h) ℓ)),
      flatten (L:=L) (merge_cost x₁ x₂ ha L (r₀:=r₀) hp hp' hH (ht.trans hu) hℓ
        (fun _ => ht) (fun _ => hu) hc) ?_⟩
    rw [gates,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul]
    exact add_le_add le_rfl (charge_le b d a hH)

#print axioms Prepared.join
end Circuit
end ErdosWoods.Comparison.Orders.Tree
