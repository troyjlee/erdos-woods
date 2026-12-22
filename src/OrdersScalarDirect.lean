import OrdersScalarFront
import OrdersScalarTerminal

/-! # Recovering the prefix gain from the basis of a restricted packet batch -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {w₀ : Size} {F₀ : Discount.Layout w₀} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k F₀.Piece}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions F₀.mesh A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face F₀.mesh A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q F₀.mesh A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

open ErdosWoods.Comparison.Orders.Radicals
variable (J : R → s.Leaf → Board K F₀ → ℕ)
  (ρ : Gal(K/ℚ)) (t : ℝ)

variable {v : FinPlace K}
  (L : ScaledModel v (exp (Z.cand p b)))
  [IsGalois ℚ K] [Profiles] [L.WindowLaws] [NeZero ℓ]


open Jets
variable {Q : Prism v.resPrime K} {C : Finset ℝ} {Y : Haar.Division (Haar.base v.resPrime) C}


open Implementation
omit [Nonempty m] [NumberField K] [IsGalois ℚ K] [Profiles] in
lemma scaled_circuit {X : Type} {M : Env X} (Ω : Circuit K m M dir) (a t : ℝ) :
    (Ω.background t).scale a = Ω.background (a*t) := by
  induction Ω <;>
    simp only [Circuit.background,Circuit.record,map_add,map_sum,Test.tap,Test.scale_run,mul_zero, *]

omit [Nonempty m] [IsGalois ℚ K] [Profiles] in
theorem front_basis {T : PanelTime K s (V.Index n c)} {a : ℝ} (i : slices p α × R) :
    let W := D.batch p b V β A₀ x r
    (W.circuits i).background (a*T.markerDepth) ≤ W.BasisTest T a := by
  let W := D.batch p b V β A₀ x r
  change _ ≤ W.terminal T _ + ((W.background T.backgroundDepth + W.background T.markerDepth).scale a)
  rw [map_add]
  refine le_trans ?_ (le_add_self.trans le_add_self)
  rw [PacketBatch.background,Implementation.base,map_sum,←scaled_circuit]
  exact Finset.single_le_sum (f:=fun j => ((W.circuits j).background T.markerDepth).scale a)
    (fun _ _ => zero_le) (mem_univ i)


omit [Nonempty m] [L.WindowLaws] [Profiles] in
theorem near_front (h : Shows J ρ r A symbol) (hu : ∀ i l x, J i l x ≤ 1)
    (sub : F₀.panelCuts v.resPrime ⊆ C) (ha : Available v Q)
    {N u a : ℝ} (hr : ∀ i, Active.frontDeep (J i) Q Y ℓ (a*u))
    (hη : Pitch η) (hp : 2*s.height*η ≤ ε) (hd : 0 ≤ a*u) (ht : 3^s.height * (a*u) ≤ a*t) :
    let W := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    ((W.prefixBill ℓ (a*u)).read L).UB ((W.BasisTest T a).read L)
      (Asymptotic.const L.U (W.frontFace ℓ (a*u) -
        I.mass * Fintype.card m * ∑ i : slices p α × R, Active.frontCredit (J i.2) v ℓ)) := by
  let W := D.batch p b V β A₀ x r
  let T := times V hh Z t N u
  have h₀ (i : slices p α × R) :
      ((W.rawSignal i).rotate ρ).solo (Active.tag (J i.2) (exp_pos (Z.cand p b)) hh) (a*t) ≤ W.BasisTest T a := by
    refine le_trans (D.exposed_one p b V β r hh Z J ρ (a*t) W.rawSignal h i) ?_
    refine le_trans ?_ le_self_add
    have hs := split_lines W.rawSignal (W.marksAt T) (D.past p b V β r) (a*t)
    exact le_add_self.trans_eq hs.symm

  have h₁ := Read.ub_finset_sup (d:=univ) fun i : slices p α × R => fun _ =>
    Active.front_price (W.rawSignal i) (W.circuits i) ρ (exp_pos (Z.cand p b)) hh L ha sub
      (hr i.2) (hu i.2) (W.uses i) hη hp hd ht
      (D.front_basis p b V β A₀ x r (T:=T) (a:=a) i) (h₀ i)
  dsimp only
  rw [PacketBatch.prefixBill,Test.read_sum]
  refine (h₁.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  rw [←map_sum,Asymptotic.const_le,sum_sub_distrib,←mul_sum _ _ (I.mass * Fintype.card m),sum_const,card_univ,
    nsmul_eq_mul,PacketBatch.frontFace]

#print axioms near_front
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
