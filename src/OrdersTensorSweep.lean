import OrdersTensorCredit
import OrdersTensorPredict

/-! # A complete C5 sweep on the actual displayed output coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount
variable {U₀ : Finset (Fin n)} {pick : Fin n → Fin c}
    {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {X : Type} [Fintype X] [Nonempty X] {E : Env X}
    {d : Type} [Fintype d] {β : Basis d ℤ (𝓞 K)}
    {xx : α → Raw K m E dir} {p : α → Track n c k}
    {hh : 0 ≤ ε} {bb : V.Clear H}
    {S : Test K E} {Z : V.Display n c H g} {u : ℝ}
    {sym : α → Fin n → Fin (k+1)}
    {cost : Fin n → ι → Gal(K/ℚ) → α → ℕ}

variable {Y R : Fin n → Type} [∀ a, Fintype (R a)] [∀ a, Fintype (Y a)]
    {W : ∀ a, Matrix (R a) (Y a) (𝓞 K)}
    {micro : ∀ a, ι → Gal(K/ℚ) → Y a → ℕ}
    {credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ}
    {pred : ∀ a, R a → Finset (R a)} {idx : ∀ a, R a → ℕ}

open NumberField Sweep.Bands ProbeCalculus
variable {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}
    {ℓ j : ℕ} [NeZero ℓ] {D₀ q₀ : ℝ}
    {T : (∀ a, Y a) → Circuit K m E dir}
    {C₀ : (∀ a, Y a) → s.Leaf → m → m → 𝓞 K}
    {inputs : (∀ a, Y a) → Raw K m E dir}
    {train : (∀ a, Y a) → Track n c k}
    {letters : ∀ a, Y a → Fin (k+1)}
    {wgt : ∀ a, Y a → ℝ}
    {logs : ∀ a, R a → Sweep.Emb K → ℝ}
    {d₁ d₂ : (∀ a, R a) → ℝ}

def packets (T : (∀ a, Y a) → Circuit K m E dir) (i : m) (x : X) (y : ∀ a, Y a) :=
  (T y).out i x

def charges (W : ∀ a, Matrix (R a) (Y a) (𝓞 K)) (T : (∀ a, Y a) → Circuit K m E dir)
    (d₁ : (∀ a, R a) → ℝ) : Test K E :=
  matrixBill (Tensor.box W) (packets T) (fun i y => (T y).typed i) d₁

def readings (A : Pattern K s k ι) (letters : ∀ a, Y a → Fin (k+1))
    (a : Fin n) (z : ι) (l : Gal(K/ℚ)) (y : Y a) :=
  (markedLeaves A (letters a y) l z).card

def fee (U₀ : Finset (Fin n)) (credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ)
    (logs : ∀ a, R a → Sweep.Emb K → ℝ) (q₀ : ℝ) (ℓ : ℕ) (i : ∀ a, R a) :=
  (∑ σ, ((∑ a, logs a (i a) σ) + q₀ - log ℓ + 10)) -
    ∑ a ∈ U₀, (weight M (perFactor credit) a i + V.totalWidth)

theorem sweep [IsGalois ℚ K] [Profiles] (G : System K)
    (F : ReadyAt (V.clock.site none) red ℓ j D₀)
    (hmesh : V.Clear H) (hs : S.Pure)
    (h : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hT : V.rawTest β inputs train Z hh t ≤ S)
    (hc : ∀ y, (inputs y).Uses (C₀ y) (T y)) (hb : ∀ y, (T y).background t ≤ S)
    (hleg : ∀ y a, a ∈ U₀ → (a,pick a,letters a (y a)) ∈ train y)
    (hp : ∀ a i j, j ∈ pred a i → idx a j < idx a i)
    (hW : ∀ a ∈ U₀, ∀ z l, Tensor.Witness (V.clock.site none).resPrime
      (W a) (pred a) (readings A letters a z l) (credit a z l))
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (hB : ∀ a ∈ U₀, ∀ z l i, credit a z l i ≤ j)
    (hP : ∀ a, Predicted (W a) (pred a) (wgt a) (logs a))
    (hz : ∀ i, Swaps (packets T i))
    (hy : ∀ i x (σ : Sweep.Emb K) a, ‖σ (packets T i x a)‖ ≤ exp (Tensor.depth wgt a + q₀))
    (hD : ∀ (i : ∀ a, R a) σ, log ℓ ≤ (∑ a, logs a (i a) σ) + q₀)
    (hE : ∀ (i : ∀ a, R a) σ, D₀ ≤ (∑ a, logs a (i a) σ) + q₀ - log ℓ)
    (hM : ∀ κ : ℝ, 0 < κ → ∀ L : ScaledModel (V.clock.site none) κ, ∀ i a,
      see L.series E u (fun x => modO ℓ (packets T i x a)) ≤ S.read L)
    (ho : ∀ i, ∀ j ∈ Tensor.past pred i, d₂ i ≤ d₂ j)
    (hd : ∀ i, 0 ≤ d₁ i) (he : ∀ i, d₁ i ≤ d₂ i) (hd' : ∀ i, d₂ i ≤ u) :
    G.C.cost (S + charges W T d₂) ≤ G.C.cost (S + charges W T d₁) +
      Fintype.card m * I.mass * ∑ i, (d₂ i-d₁ i) * V.fee U₀ credit logs q₀ ℓ i := by
  have hm' : ∀ a z l y, readings A letters a z l y ≤ j :=
    fun a z l y => (card_le_univ _).trans hm
  have hw := V.demand_pivots (pick:=pick) hp hW
  have e i := V.provided (bb:=hmesh) (sym:=fun y a => letters a (y a))
    h hpad hu ht hT hc hb hleg i
  have H := F.predict G hs hu (Tensor.earlier hp) ho hd he hd' (Tensor.predicted hp hP)
    hz hy (fun i y => (T y).typed i) hD hE hM e
    (V.demand_le hj (fun a _ z l y => hm' a z l (y a))) hw
    (V.demand_le hj (fun a ha z l i => hB a ha z l (i a)))
  simp only [unitCost,fixed_credit] at H
  exact H

#print axioms sweep
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
