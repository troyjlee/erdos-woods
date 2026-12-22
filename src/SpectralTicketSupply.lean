import SpectralOfferBlocks

/-!
# Combining the current and previous supplies in the same sweep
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

variable {source : C → Gal(K/ℚ) → Λ → ℕ}

omit [Fintype C] in
theorem ticket_supply [IsGalois ℚ K] (hd : ∀ a, 0 ≤ d a)
    (high : ∀ a, d a + H ≤ level) (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (hprev : ∀ o i, (e o).2 < i → e.symm ((e o).1,i) ∈ p o)
    (hw : Pivots v.resPrime N p source n)
    (o : Ω) (k : m) (ha : Z.Inputs T I source level V (z k))
    (ht : ∀ y, A₀.Typed I (fun x => z k x y))
    {V' : Reading L.series A₀}
    (hV : initial D place hh Z T I j d (block e N z) V ≤ V')
    (ho : ∀ i ∈ p o, see L.series A₀ (upperAt e d H G o) (form N (z k) i) ≤ V') :
    Z.Supply T I (Y.reduce K) (ticket D place hh hr hH e n d j o) V' (form N (z k) o) := by
  have h₁ := (initial_le D place hh Z T).mp hV
  have hf : 0 ≤ floorAt e d H o :=
    add_nonneg (hd _) (div_nonneg hH (by norm_num))
  refine Supply.add_orders ?_ (ha.resolve hw ht hf (upper_ge e d G hH o)
    ((upper_le e d G hH o).trans (high _)) (le_trans le_sup_left h₁.1) ho)
  have hy : ∀ i, A₀.Typed I (block e N z (e o).1 k i) := fun i => form_typed ht
  have hs := bonus_supply D place hh hr hH (rate_nonneg G) Z T (hd (e o).1) hy hp
    (fun c => h₁.2 c (e o).1 k) (e o).2 (fun i hi => mem_visible.mpr (ho _ (hprev o i hi)))
  rw [block_at] at hs
  exact hs

#print axioms ticket_supply

end ErdosWoods.Comparison.Orders.Tree.Polar
