import OrdersTableGrowth

/-!
# A common charge per internal gate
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

open SectorTap

def gates : Shape → ℕ
  | .leaf => 0
  | .fork l r => gates l + gates r + 1

theorem gate_count (s : Shape) : gates s + 1 = Fintype.card s.Leaf := by
  induction s with
  | leaf => rfl
  | fork l r h₁ h₂ =>
    change _ = Fintype.card (l.Leaf ⊕ r.Leaf)
    rw [Fintype.card_sum, ← h₁, ← h₂,gates]
    omega

def runLength (s : Shape) (g : s.Leaf → ℝ) (h ℓ : ℝ) :=
  (∑ j, g j) + gates s * (h+3*ℓ)

theorem length_pos {g : s.Leaf → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ) : 0 ≤ runLength s g h ℓ :=
  add_nonneg (Finset.sum_nonneg fun i _ => hg i) (by positivity)

theorem length_join (g : (Shape.fork l r).Leaf → ℝ) :
    runLength (.fork l r) g h ℓ =
      runLength l (fun i => g (.inl i)) h ℓ +
      runLength r (fun i => g (.inr i)) h ℓ + h + 3*ℓ := by
  unfold runLength
  rw [Shape.sum_fork,gates,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  ring

def tariff (b d : Type) (H R ℓ : ℝ) :=
  H*(Nat.card (b × d)*(4*exp (-ℓ))) + 2*fee (Nat.card (b × d)) H 2 R ℓ

theorem charge_le (b d : Type) (a : OAI.NumberTheory.Beal.Angle)
    (ht : 0 ≤ H) :
    Shadow.charge b d (Jets.output a) H R ℓ ≤ tariff b d H R ℓ := by
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hm : a.mid.mass ≤ 1 := by
      rw [a.mass_mid,a.omega_eq]
      nlinarith [a.small, a.pos]
    exact mul_le_of_le_one_left ht hm
  · unfold fee
    gcongr
    change a.all.hi-a.all.lo ≤ 2
    linarith [a.all_hi,a.all_lo]

theorem flatten {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    {P : Reading L.series (A.prod B)} {p α γ : ℝ}
    (hy : Shadow.Transparent A B P p α) (h : α ≤ γ) :
    Shadow.Transparent A B P p γ := by
  intro Z _ _ F f hf T
  obtain ⟨hu,hv⟩ := hy hf T
  exact ⟨hu,hv.trans (add_le_add le_rfl
    (Asymptotic.const_le.mpr (add_le_add le_rfl h)))⟩

end Circuit
end ErdosWoods.Comparison.Orders.Tree
