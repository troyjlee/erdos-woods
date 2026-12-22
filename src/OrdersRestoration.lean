import OrdersShadowGate

/-!
# Simultaneous restoration of all coordinates after a leafwise extension
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

variable {f : 𝓞 K →+* G}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {y : Signal W Y} {m₀ : b → b → b → 𝓞 K}

abbrev front (f : 𝓞 K →+* G) (C : Circuit K b A q) (w : Signal W X)
    (j : s.Leaf) (k : b) : Signal W G :=
  fun i ω => f (C.terminal j k (w i ω))

private theorem descend {l r : ℕ} (hu : 0 ≤ u)
    (ht : 3^(max l r + 1) * u ≤ t) {i : ℕ} (hi : i ≤ max l r) :
    3^i * (3*u) ≤ t := by
  rw [pow_succ,mul_assoc] at ht
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi) (by positivity)).trans ht

private def view : ∀ {s I} (q : Direction η s I), Circuit K b A q → Prop
  | _,_,.leaf _ _,_ => True
  | _,_,.fork a ha l r,E => ∃ (x : Circuit K b A l) (y : Circuit K b A r)
      (z : b → X → 𝓞 K) (tz : ∀ k, A.Typed a.mid (z k)) (m' : b → b → b → 𝓞 K),
      E = .fork (ha:=ha) x y z tz m'

omit [NumberField K] [Finite X] [Nonempty X] [Fintype b] in
private theorem viewed (C : Circuit K b A q) : view q C := by
  cases C with
  | leaf => trivial
  | fork x y z tz m => exact ⟨x,y,z,tz,m,rfl⟩

theorem transfer (f : 𝓞 K →+* G) (C : Circuit K b A q) (E : Circuit K b B q)
    (hc : C.SameTable m₀) (he : E.SameTable m₀)
    (ho : W.Sees ((C.background H).read L) w) (hn : W.Sees ((E.background M).read L) y)
    (hT : t ≤ H) (hM : t ≤ M) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (r : s.Leaf → 𝓞 K) (h : ∀ j k, Warm W (q.sector j) t
      (E.front f y j k - dye W (f (r j)) * C.front f w j k)) (k : b) :
    Warm W I u (E.ink f y k - dye W (f (∏ j, r j)) * C.ink f w k) := by
  induction C generalizing u k with
  | leaf x tx =>
    cases E with
    | leaf z tz =>
      let _ : Unique Shape.leaf.Leaf := inferInstanceAs (Unique Unit)
      rw [Fintype.prod_unique]
      exact (h () k).cool (by simpa [Shape.height] using ht)
  | @fork a ha l r' L₁ L₂ x z p tp e X Z =>
    have hh := viewed E
    rw [view] at hh
    obtain ⟨x',z',p',tp',e',rfl⟩ := hh
    · have h₁ : x.SameTable m₀ ∧ z.SameTable m₀ ∧ e=m₀ := hc
      have h₂ : x'.SameTable m₀ ∧ z'.SameTable m₀ ∧ e'=m₀ := he
      have he₁ := h₁.2.2
      have he₂ := h₂.2.2
      subst e e'
      have ho' := ho
      have hn' := hn
      rw [background,Test.read_add,Test.read_add,Test.read_add,World.sees_sup,World.sees_sup,
        World.sees_sup] at ho' hn'
      rw [Shape.height] at ht
      have hut : u ≤ t := (le_mul_of_one_le_left hu
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans ht
      have hp : (∏ j, r j) = (∏ j : l.Leaf, r (.inl j)) * ∏ j : r'.Leaf, r (.inr j) :=
        Fintype.prod_sum_type (r : l.Leaf ⊕ r'.Leaf → 𝓞 K)
      rw [hp,map_mul]
      refine Digit.gate_change hu (hut.trans hM) (hut.trans hT)
        (x.cold f ho'.1.1.1) (z'.cold f hn'.1.1.2) ?_ ?_
        (slot_project f hn k) (slot_project f ho k)
      · exact X x' h₁.1 h₂.1 ho'.1.1.1 hn'.1.1.1 (by positivity)
          (descend hu ht (le_max_left _ _)) (fun i => r (.inl i)) (fun i => h (.inl i))
      · exact Z z' h₁.2.1 h₂.2.1 ho'.1.1.2 hn'.1.1.2 (by positivity)
          (descend hu ht (le_max_right _ _)) (fun i => r (.inr i)) (fun i => h (.inr i))

#print axioms transfer
end Circuit
end ErdosWoods.Comparison.Orders.Tree
