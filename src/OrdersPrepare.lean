import OrdersPreparedMerge

/-!
# Construction of finite integral shadows

The generated registers and circuit are independent of the place,
the scaling parameter, the limit model and the height of the taps.
The charge bound remains valid over every admissible base change.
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

/-- Finite uniform form of the shadow lemma, for a tree with a prescribed
integral multiplication table and arbitrary, possibly dependent, input. -/
theorem prepare (q : Direction η s I) (x : s.Leaf → b → X → 𝓞 K) (g : s.Leaf → ℝ)
    (tx : ∀ j i, A.Typed (q.sector j) (x j i)) (h₀ : ∀ j, 0 ≤ g j)
    (hx : ∀ j z, Short β (fun i => x j i z) (g j))
    (hm : Growth β m₀ h) (hℓ : 0 ≤ ℓ) (hR : runLength s g h ℓ ≤ R) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (C : Circuit K b (A.prod B) q),
      Prepared C x β m₀ R ℓ (runLength s g h ℓ) := by
  induction q with
  | leaf I hi =>
    let B := Env.atom I Unit
    have hc := start (m₀:=m₀) (x ()) (tx ()) (hx ()) hi R ℓ B
    have e : runLength Shape.leaf g h ℓ = g () := by
      rw [runLength,gates,Nat.cast_zero,zero_mul,add_zero]
      change (∑ j : Unit, g j) = _
      exact Fintype.sum_unique (fun j : Unit => g j)
    rw [e]
    exact ⟨Unit,inferInstance,inferInstance,B,_,hc⟩
  | @fork l r a ha q₁ q₂ ih₁ ih₂ =>
    let g₁ (j : l.Leaf) := g (.inl j)
    let g₂ (j : r.Leaf) := g (.inr j)
    have hl := length_pos (s:=l) (g:=g₁) (fun j => h₀ (.inl j)) hm.1 hℓ
    have hr := length_pos (s:=r) (g:=g₂) (fun j => h₀ (.inr j)) hm.1 hℓ
    rw [length_join] at hR ⊢
    change runLength l g₁ h ℓ + runLength r g₂ h ℓ + h + 3*ℓ ≤ R at hR
    obtain ⟨Y,_,_,B,u,hu⟩ := ih₁ (fun j => x (.inl j)) g₁ (fun j => tx (.inl j))
      (fun j => h₀ (.inl j)) (fun j => hx (.inl j)) (by linarith [hm.1])
    obtain ⟨Z,_,_,F,v,hv⟩ := ih₂ (fun j => x (.inr j)) g₂ (fun j => tx (.inr j))
      (fun j => h₀ (.inr j)) (fun j => hx (.inr j)) (by linarith [hm.1])
    have he := Prepared.join (x:=x) hu hv hm hℓ hl hr (by linarith) ha
    exact ⟨_,inferInstance,inferInstance,_,_,he⟩

#print axioms prepare
end Circuit
end ErdosWoods.Comparison.Orders.Tree
