import SpectralCharged

/-!
# Attach full earlier orders to the fractional sweep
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

def rate (G : ℕ) := Adjustable.fraction (Fin (G^2))

theorem rate_nonneg (G : ℕ) : 0 ≤ rate G := by
  unfold rate Adjustable.fraction
  positivity

theorem rate_le (G : ℕ) : rate G ≤ 1 := by
  by_cases h : G = 0
  · simp [rate,Adjustable.fraction,h]
  · unfold rate Adjustable.fraction
    exact inv_le_one_of_one_le₀ (by rw [Fintype.card_fin]; exact_mod_cast Nat.one_le_pow _ _ (by omega))

def floorAt (d : α → ℝ) (H : ℝ) (o : Ω) := d (e o).1 + H/2
def upperAt (d : α → ℝ) (H : ℝ) (G : ℕ) (o : Ω) := floorAt e d H o + rate G * (H/2)

omit [Fintype R] [LinearOrder R] [Fintype α] [Fintype Ω] in
theorem upper_ge (d : α → ℝ) (G : ℕ) (hH : 0 ≤ H) (o : Ω) :
    floorAt e d H o ≤ upperAt e d H G o :=
  le_add_of_nonneg_right (mul_nonneg (rate_nonneg _) (div_nonneg hH (by norm_num : (0:ℝ) ≤ 2)))

omit [Fintype R] [LinearOrder R] [Fintype α] [Fintype Ω] in
theorem upper_le (d : α → ℝ) (G : ℕ) (hH : 0 ≤ H) (o : Ω) :
    upperAt e d H G o ≤ d (e o).1 + H := by
  unfold upperAt floorAt
  linarith [mul_le_of_le_one_left (div_nonneg hH (by norm_num : (0:ℝ) ≤ 2)) (rate_le G)]

def ticket (d : α → ℝ) (j : ℕ) (o : Ω) :
    Quote C Gal(K/ℚ) (Y.Places K) j (floorAt e d H o) (upperAt e d H G o) :=
  addOrders (offer D place hh hr hH (rate_nonneg G) j (floorAt e d H o) (e o).2)
    (fun z l => n z l o) (upper_ge e d G hH o)

omit [Fintype α] [Fintype Ω] in
theorem ticket_discount
    (hz : ∀ c x o, n (place (c,x)).1 (place (c,x)).2 o = 0)
    (hn : ∀ z l o, n z l o ≤ j) (o : Ω) :
    Z.discount (Y.field K) (ticket D place hh hr hH e n d j o) =
      Z.discount (Y.field K)
        (offer D place hh hr hH (rate_nonneg G) j 0 (e o).2) +
      rate G * (H/2) * Z.Credit (fun z l => n z l o) := by
  refine (discount_addOrders Z (Y.field K) (upper_ge e d G hH o)
    (vacant D place hh hr hH (rate_nonneg G) (fun z l => n z l o)
      (fun c x => hz c x o) (e o).2) (fun z l => hn z l o)).trans ?_
  simp only [upperAt,add_sub_cancel_left]
  rfl

#print axioms ticket_discount

end ErdosWoods.Comparison.Orders.Tree.Polar
