import SpectralOfferHistory

/-!
# Sweep cost after all reductions from both kinds of readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset Width
open scoped Classical
open ErdosWoods.Comparison.Orders.Metric
open Sweep.Bands
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {I : Sector} {R : Type} [Fintype R] [LinearOrder R] {M : Matrix R R (𝓞 K)}
  {A C : Type} [Fintype A] [Fintype C]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

open Sweep
variable (Z : Bands v.resPrime C) (T : Frame L.series P b)
  {U : Type} [Fintype U] [Nonempty U] {E : Env U} {x : R → U → 𝓞 K}
  {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {y : R → X → 𝓞 K}
  {V : Reading L.series A₀} {F W : Reading L.series (E.prod A₀)}
  {c : Fin (G^2)}

variable {α m : Type} [Fintype α] [Fintype m]
   {xa : α → m → R → U → 𝓞 K} {ya : α → m → R → X → 𝓞 K}
   {V₀ : Reading L.series E} {d : α → ℝ}

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (e : Ω ≃ α × R)
    {p : Ω → Finset Ω} {idx : Ω → ℕ}
    {N : Matrix Ω Λ (𝓞 K)} {z : m → X → Λ → 𝓞 K}
    {logs : Ω → Sweep.Emb K → ℝ} {weights : Λ → ℝ}
    {level lower base : ℝ} {ℓ : ℕ}
    (n : C → Gal(K/ℚ) → Ω → ℕ)

def saving (w : A → ℝ) (j : ℕ) :=
  rate G * ∑ c, ((D c).jetTotal w j + (D c).resTotal Y c hh)

def bill (α : Type) [Fintype α] (w : A → ℝ) (j : ℕ)
    (logs : Ω → Sweep.Emb K → ℝ) (ℓ : ℕ) (base : ℝ) :=
  rate G * (H/2) * (∑ o, Z.unitCost n logs ℓ base o) -
    Fintype.card α * saving D hh w j

theorem total_bill (w : A → ℝ) (hle : ∀ c x, (Z.band (place (c,x)).1).len = w x)
    (hz : ∀ c x o, n (place (c,x)).1 (place (c,x)).2 o = 0)
    (hn : ∀ z l o, n z l o ≤ j) :
    (∑ o, tariff (ticket D place hh hr hH e n d j) Z (Y.field K) ℓ base logs o) =
      bill D hh Z n α w j logs ℓ base := by
  let cost (i : R) := Z.discount (Y.field K)
    (offer D place hh hr hH (rate_nonneg G) j 0 i)
  have he : (∑ o, cost (e o).2) = Fintype.card α * saving D hh w j := by
    rw [e.sum_comp (fun z => cost z.2),Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact congrArg (fun z : ℝ => (Fintype.card α:ℝ)*z) (total_offer D place hh hr hH (rate_nonneg G) Z w hle)
  rw [bill,←he,Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [tariff,ticket_discount D place hh hr hH Z e n hz hn,unitCost,upperAt,add_sub_cancel_left]
  unfold cost
  ring

#print axioms total_bill

end ErdosWoods.Comparison.Orders.Tree.Polar
