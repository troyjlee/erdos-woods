import SpectralTicketSupply

/-!
# The reduced-depth auxiliary sweep with its measured price
-/

set_option maxHeartbeats 1200000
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

variable [IsGalois ℚ K] [NeZero ℓ]

include hr hH in
theorem auxiliary_price (w : A → ℝ)
    (hle : ∀ c x, (Z.band (place (c,x)).1).len = w x)
    (hz : ∀ c x o, n (place (c,x)).1 (place (c,x)).2 o = 0)
    (hn : ∀ z l o, n z l o ≤ j)
    (hd : ∀ a, 0 ≤ d a) (high : ∀ a, d a + H ≤ level)
    (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (hprev : ∀ o i, (e o).2 < i → e.symm ((e o).1,i) ∈ p o)
    (hw : Pivots v.resPrime N p source n)
    (hi : ∀ o, ∀ i ∈ p o, idx i < idx o)
    (ho : ∀ o, ∀ i ∈ p o, d (e o).1 ≤ d (e i).1)
    (hs : Predicted N p weights logs)
    (hf : ∀ k, Swaps (z k)) (hy : ∀ k x (σ : Sweep.Emb K) a, ‖σ (z k x a)‖ ≤ Real.exp (weights a+base))
    (ht : ∀ k y, A₀.Typed I (fun x => z k x y))
    (hc : ∀ o σ, Real.log ℓ ≤ logs o σ + base)
    (hl : ∀ o σ, lower ≤ logs o σ + base - Real.log ℓ)
    (hb : ∀ k a, see L.series A₀ level (fun x => modO ℓ (z k x a)) ≤ V)
    (ha : ∀ k, Z.Inputs T I source level V (z k))
    (hB : Z.Budgeted T (Y.reduce K) ℓ j level lower) :
    (V ⊔ lights L A₀ d (H/2 + rate G * (H/2)) (block e N z)).cost ≤
      (initial D place hh Z T I j d (block e N z) V).cost +
      Asymptotic.const L.U (Fintype.card m * I.mass * bill D hh Z n α w j logs ℓ base) := by
  let W := initial D place hh Z T I j d (block e N z) V
  have he : V ⊔ lights L A₀ d (H/2) (block e N z) ≤ W :=
    ((initial_le D place hh Z T).mp (le_refl W)).1
  have hlit (o k) : see L.series A₀ (floorAt e d H o) (form N (z k) o) ≤ W := by
    rw [←block_at e k o]
    exact mem_visible.mp (lit.mp (le_trans le_sup_right he) (e o).1 k (e o).2)
  have h₂ : ∀ o, upperAt e d H G o ≤ level :=
    fun o => (upper_le e d G hH o).trans (high _)
  have h₃ := hB.rows (ticket D place hh hr hH e n d j) hi
    (fun o i hi => add_le_add (add_le_add (ho o i hi) le_rfl) le_rfl)
    (fun o => add_nonneg (hd _) (div_nonneg hH (by norm_num)))
    (upper_ge e d G hH) h₂ hs hf hy ht hc hl hlit
    (fun o k => linear_prefix (h₂ o) (fun a => (hb k a).trans (le_trans le_sup_left he)))
    (fun o k _ hu => ticket_supply D place hh hr hH Z T e n hd high hp hprev hw o k
      (ha k) (ht k) hu)
  rw [voices_upper,total_bill D place hh hr hH Z e n w hle hz hn] at h₃
  exact (Read.cost_mono (sup_le_sup (le_trans le_sup_left he) le_rfl)).trans h₃

#print axioms auxiliary_price

end ErdosWoods.Comparison.Orders.Tree.Polar
