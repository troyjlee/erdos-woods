import OrdersPeriods

/-!
# Reading all fresh digits at the same scale

Neither the original nor the next vectors have to be independent.
For each leaf, specify precisely which conjugates are active. The
separation condition is a condition on the finite alphabets.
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

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
variable {r : s.Leaf → 𝓞 K} {x y : Raw K b A q} {labels : s.Leaf → Finset Gal(K/ℚ)}
  {j : s.Leaf} {i : b}

/-- Periods covering one complete residue field and lying below the
first local valuation threshold. -/
def Fresh (v : FinPlace K) (κ t : ℝ) (labels : s.Leaf → Finset Gal(K/ℚ))
    (y : Raw K b A q) (T : Test K A) : Prop :=
  ∀ j τ, τ ∈ labels j → ∃ F : Finset Band,
    Covers (Fintype.card (Res v)) (Digits.bands F) ∧
    (∀ D ∈ F, D.hi * t ≤ κ * Real.log v.step) ∧
    (∀ D ∈ F, y.line j τ D t ≤ T)

/-- The active reductions distinguish each new additive digit. -/
def Separates (v : FinPlace K) (labels : s.Leaf → Finset Gal(K/ℚ)) (r : s.Leaf → 𝓞 K)
    (x y : Raw K b A q) : Prop :=
  ∀ j i z z', (∀ τ ∈ labels j,
    Res.red v (τ⁻¹ • y.val j i z) = Res.red v (τ⁻¹ • y.val j i z')) →
    y.val j i z - r j * x.val j i z = y.val j i z' - r j * x.val j i z'

theorem Fresh.advance [L.WindowLaws] [Profiles] {δ : 𝓞 K}
    (h : Fresh v κ t labels y T) (hd : Residue.Uniform v δ) (ht : 0 ≤ t)
    (hw : W.Sees (T.read L) w) (hs : Separates v labels r x y) (j : s.Leaf) (i : b) :
    W.At (up t) (fun a p => y.val j i (w a p) - r j * x.val j i (w a p)) := by
  have hf : W.At (up t)
      (fun a p (g : labels j) => Res.red v (g.val⁻¹ • y.val j i (w a p))) := by
    apply World.at_pi.mpr
    intro g
    obtain ⟨F,hc,hl,hm⟩ := h j _ g.property
    exact Digits.readback (y.typed j i) hd hc ht
      (fun D hD => by simpa [Digits.val_uniform hd] using hl D hD)
      hw (fun D hD => (y.one_le _ i).trans (hm D hD))
  exact hf.of_factors (.of_forall fun _ _ _ he =>
    hs j i _ _ (fun τ hτ => congrFun he ⟨τ,hτ⟩))

#print axioms Fresh.advance
end ErdosWoods.Comparison.Orders.Tree
