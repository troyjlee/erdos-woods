import OrdersRecorder

/-! # Uniform accuracy for arbitrary choices of the priming matrices -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable {V} [Nonempty α] [IsGalois ℚ K] [Profiles] [NeZero ℓ]
variable {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}

theorem accurate
    (D : Instructions M A (V.clock.site none).resPrime symbol penalty H B n c)
    (h : ℕ)
    (ht' : t ≤ N) (hmesh : V.Clear U)
    (h₀ : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hd : 0 ≤ δ)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (rdy : ReadyAt (V.clock.site none) red ℓ j lower)
    (hB : 0 ≤ B) (h₁ : 0 ≤ w) (hr : 0 ≤ r)
    (hπ : ∀ i, 0 ≤ penalty i ∧ penalty i ≤ B)
    (hsp : n * B + log ℓ + max lower 0 ≤ w)
    (hx : Startup (c:=c) β A₀ x V penalty w r)
    (hf : Calibrated β A₀ x hh Z G penalty t N u w E ℓ) :
    Accurate (Tensor.past (D.pred h)) u E (limitRate K w B n) (startupLoss K r)
      (D.price h β A₀ x hh Z G t N u ℓ) (D.rate h w ℓ) := by
  have hO : w ≤ offset V n h w r := by
    have hw : 0 ≤ V.totalWidth := by
      rw [←V.item_width]
      exact sum_nonneg fun y _ => (V.band y).len_pos.le
    unfold offset
    exact (le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right (by positivity))
  have hd₀ (i : Fin n → α) σ :
      max lower 0 + log ℓ ≤ (∑ a, D.logs h a (i a) σ) + offset V n h w r := by
    linarith only [D.residual_floor h (fun j => (hπ j).2) i σ,hsp,hO]
  choose W' hW' using D.inverse h
  let L : Fin n → α → Fin (k+1) := fun _ => symbol
  refine V.press_accurate (Y:=fun _ => α) (R:=fun _ => α) (U₀:=active n h)
    (pred:=D.pred h) (logs:=D.logs h) (pick:=D.pick) (letters:=L)
    (W:=D.op h) (credit:=D.credit) (train:=D.train h)
    (q₀:=offset V n h w r) A₀ x G rdy hmesh ht' h₀ hpad hu ht
    (fun i _ ha => scheduled ha) (D.earlier h) ?_ hj hm ?_ (D.predicts h)
    ?_ ?_ ?_ (fun _ => rfl) W' (by intro l; rw [hW']; congr!) (D.rate_balance h w ℓ)
    (show 0 ≤ limitRate K w B n by unfold limitRate;positivity)
    (show 0 ≤ startupLoss K r by unfold startupLoss;positivity)
    (D.rate_le h hB (fun j => (hπ j).1) (Nat.pos_of_ne_zero (NeZero.ne ℓ))) ?_
    (fun i => hf i _ chronological)
  · intro a ha z l
    simp only [op,pred,mem_active.mp ha,ite_true]
    exact (D.face a).pivots z l
  · exact fun a _ z l i => ((D.face a).credit_le z l i).trans hm
  · intro i
    refine (hx i _ chronological).trans ?_
    have hg := combined_rate (symbol:=symbol) (penalty:=penalty) (w:=w) h V β hd i D.pick
    unfold offset at hg ⊢
    linarith only [hg]
  · exact fun i σ => by linarith only [hd₀ i σ,le_max_right lower (0:ℝ)]
  · exact fun i σ => by linarith only [hd₀ i σ,le_max_left lower (0:ℝ)]
  · exact fun i => (D.fee_exact h V r w ℓ i).le

#print axioms accurate
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
