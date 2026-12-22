import OrdersArrayError

/-! # Calibration on an array with individual integer widths -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
open Tiling Filter
variable {ρ δ e t' H M : ℝ} {k z c' : ℕ} {ι' : Type} [Fintype ι']
  {mesh : Mesh ι'} {A' : Pattern K s k ι'}
  (V : Palette D mesh A' δ) (p : Palette.Track z c' k)
  (hℓ : 0 ≤ ℓ)

open Schedule
variable {χ : Type} {J J' : Steps K D s χ}


open Tiling.Palette
variable {α : Type} {u : (Fin z → α) → ℕ} (hu : ∀ i, 0 < u i)
  {w r N : ℝ} {penalty : α → ℝ} {V}

variable {W : ℝ} [IsGalois ℚ K] (q : Direction η s I)
  (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
  (hc' : 0 ≤ c) (hm : s.height ≤ m) (hd : 0 ≤ δ)
  (hρ : 0 < ρ)
  (hp : ∀ l : Palette.Track z c' k, l.legal →
    (l.length:ℝ)*(V.clock.level (Fin.last k) + mesh.high + k*δ) ≤ W)
  (htail : ∀ i, tailCost (m:=m) (s:=s) (b:=b) β R (u i) C c ℓ W (H+Deck.bias m M t) ≤ ρ)
include hf hC hc hc' hm hd hρ hp htail
variable (he : 0 ≤ e)
variable {J₀ : Type} (r : J₀ → ℕ)


theorem calibrated_array {U : ℝ} (hw : ∀ i, width (v:=v) (m:=m) (D:=D) (u i) =
      Instructions.width penalty w i)
    (hr : ∀ i j, r j ∣ D^(2^m*u i)) (he' : 2*((k:ℝ)+1)*δ ≤ e)
    (hU : ∀ i, (R.deck (F.widths (u i) (hu i)) m).Budget η M t H)
    (ht : 3^s.height*t ≤ t') (hN : t' ≤ H+Deck.bias m M t)
    (hL : ∀ i, finrank ℚ K * (3*Deck.lag m η M t *
      width (v:=v) (m:=m) (D:=D) (u i)) ≤ 1/4)
    (hF : ∀ i, 4*Deck.Wires.waste (R.deck (F.widths (u i) (hu i)) m) η I t ≤ I.mass*b/4)
    (hC' : 4*ρ + 2*Fintype.card (V.Index z c')*ρ + ρ ≤ I.mass*b/2)
    (hT : t*(z * (Fintype.card s.Leaf * (finrank ℚ K * ((k:ℝ)*δ)))) +
      t' * (Fintype.card (V.Index z c')*(2*e)) ≤ 1) [Finite α] :
    ∀ᶠ g : ℝ in atTop, ∀ (Z : V.Display z c' U g) (G : System K), ∀ j,
      Instructions.Calibrated β (F.compiler β R hℓ) (F.array β R hu q) he Z G penalty t'
        (H+Deck.bias m M t) t w 1 (r j) := by
  suffices hh : ∀ᶠ g : ℝ in atTop, ∀ i, ∀ l : Track z c' k, l.legal →
      ∀ (Z : V.Display z c' U g) (G : System K) (j : J₀) (y : ℝ), 0 ≤ y → y ≤ t →
      |V.full β (F.compiler β R hℓ) (F.array β R hu q i) l he Z G t'
        (H+Deck.bias m M t) t y (r j) -
      b * I.mass * (finrank ℚ K * (t*log (r j)) +
        y*Instructions.reference K penalty w (r j) i)| ≤ b * I.mass by
    filter_upwards [hh] with g hg
    intro Z G j i l hl y hy ht'
    simpa only [Fintype.card_fin,mul_one] using hg i l hl Z G j y hy ht'
  apply Filter.eventually_all.mpr
  intro i
  apply Track.eventually
  intro l hl
  filter_upwards [F.calibration β R _ (hu i) V l hℓ q hl he hd he' hf hc hm
    (hU i) ht hN hρ] with g hg
  intro Z G j y hy hy'
  let a := width (v:=v) (m:=m) (D:=D) (u i)
  have href : b * I.mass * (finrank ℚ K * (t*log (r j)) +
      y*Instructions.reference K penalty w (r j) i) = reference I (r j) t y a K b := by
    unfold Instructions.reference reference a
    rw [hw]; ring
  rw [href]
  have hgood := hg Z G hy hy' (hr i j)
  dsimp only at hgood
  unfold a array
  have ht₀ := (hU i).ht
  have hI := I.mass_pos
  rw [abs_sub_le_iff]
  constructor
  · refine hgood.2.trans ?_
    rw [mul_comm (b:ℝ)]
    apply mul_le_of_le_one_right (by positivity)
    refine le_trans (add_le_add_left ?_ _) hT
    gcongr
    exact Track.size hl
  · have hs := F.debit_total β R l hℓ hu q hf hC hc hc' hm hd hρ hp htail
      ((le_trans (mul_nonneg (by positivity) ht₀) ht).trans hN) hl i
    unfold array at hs
    linarith only [hgood.1,hs,hC',hF i,mul_le_mul_of_nonneg_left (hL i)
      (by positivity : 0 ≤ I.mass*b)]

#print axioms calibrated_array
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
