import OrdersSweepPanel
import OrdersSweepBackground
import OrdersTensorSweep

/-! # The tensor sweep bound with calibrated source packets -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
    {train : (∀ a, Y a) → Track n c k}
    {letters : ∀ a, Y a → Fin (k+1)}
    {wgt : ∀ a, Y a → ℝ}
    {logs : ∀ a, R a → Sweep.Emb K → ℝ}
    {d₁ d₂ : (∀ a, R a) → ℝ}


open Implementation Shadow
variable (A₀ : Method β m s) (src : (∀ a, Y a) → Source K m dir) {N : ℝ}

theorem press_sweep [IsGalois ℚ K] [Profiles] (G : System K)
    (F : ReadyAt (V.clock.site none) red ℓ j D₀)
    (hmesh : V.Clear H) (ht' : t ≤ N)
    (h : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hleg : ∀ y a, a ∈ U₀ → (a,pick a,letters a (y a)) ∈ train y)
    (hp : ∀ a i j, j ∈ pred a i → idx a j < idx a i)
    (hW : ∀ a ∈ U₀, ∀ z l, Tensor.Witness (V.clock.site none).resPrime
      (W a) (pred a) (readings A letters a z l) (credit a z l))
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (hB : ∀ a ∈ U₀, ∀ z l i, credit a z l i ≤ j)
    (hP : ∀ a, Predicted (W a) (pred a) (wgt a) (logs a))
    (hy : ∀ a, A₀.length (V.sources β src train a) + log (ModO.repConstant β + 1) ≤
      Tensor.depth wgt a + q₀)
    (hD : ∀ (i : ∀ a, R a) σ, log ℓ ≤ (∑ a, logs a (i a) σ) + q₀)
    (hE : ∀ (i : ∀ a, R a) σ, D₀ ≤ (∑ a, logs a (i a) σ) + q₀ - log ℓ)
    (ho : ∀ i, ∀ j ∈ Tensor.past pred i, d₂ i ≤ d₂ j)
    (hd : ∀ i, 0 ≤ d₁ i) (he : ∀ i, d₁ i ≤ d₂ i) (hd' : ∀ i, d₂ i ≤ u) :
    V.press β A₀ src train hh Z G t N u ℓ (Tensor.box W) d₂ ≤
      V.press β A₀ src train hh Z G t N u ℓ (Tensor.box W) d₁ +
      Fintype.card m * I.mass * ∑ i, (d₂ i-d₁ i) * V.fee U₀ credit logs q₀ ℓ i := by
  let x := V.sources β src train
  let C i := A₀.plan (x i)
  let E i := (x i).env
  let T := combined C (index_map E)
  let B := (Book.join (V.histories β train)).family V.scheme Z.timeAt hh
  let S := slate C B ℓ u t N + base C (index_map E) t
  let _ := Fintype.ofFinite (((i : ∀ a, Y a) → (x i).X) × (∀ i, (C i).D))
  have hs : S.Pure := by
    rw [Test.Pure,show S = _ + _ from rfl,Test.all_add]
    exact ⟨slate_pure _ _ _ _ _ _,(base_taps _ _ _).pure⟩
  have h₁ : V.rawTest β (raw C (index_map E)) train Z hh t ≤ S :=
    (slate_marks C B ℓ u t N).trans le_self_add
  have h₂ (i) : (T i).background t ≤ S :=
    (retain_bg C (index_map E) t i).trans le_add_self
  have h₃ (k z) (σ : K →+* ℂ) a :
      ‖σ (packets T k z a)‖ ≤ exp (Tensor.depth wgt a + q₀) := by
    apply le_trans _ (exp_le_exp.mpr (hy a))
    unfold packets T
    erw [combined,Circuit.out_pull]
    exact method_bound β A₀ (x a) k _ σ
  have h₄ (κ : ℝ) (_ : 0 < κ) (L : ScaledModel (V.clock.site none) κ) (k a) :
      see L.series _ u (fun z => modO ℓ (packets T k z a)) ≤ S.read L := by
    unfold S
    rw [Test.read_add]
    exact le_sup_of_le_left (slate_front C B ℓ u t N L k a)
  have h₅ := V.sweep G F hmesh hs h hpad hu ht h₁ (combines C (index_map E)) h₂
    hleg hp hW hj hm hB hP (swaps C) h₃ hD hE h₄ ho hd he hd'
  unfold press price Method.fleet Method.amount
  rw [extended_value _ _ _ _ _ _ _ _ ht',extended_value _ _ _ _ _ _ _ _ ht']
  exact (sub_le_sub (sub_le_sub h₅ le_rfl) le_rfl).trans_eq
    (by rw [add_sub_right_comm,add_sub_right_comm];rfl)

#print axioms press_sweep
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
