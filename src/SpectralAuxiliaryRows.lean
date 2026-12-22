import SpectralTestEndpoints

/-!
# Data for the final sweep on the auxiliary alphabet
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

variable {Uc : Fin (G^2) → Type} [∀ c, Fintype (Uc c)] [∀ c, Nonempty (Uc c)]
   {Ec : ∀ c, Env (Uc c)}
   {xc : ∀ c, α → m → R → Uc c → 𝓞 K}
   {Vc : ∀ c, Reading L.series (Ec c)}
   {Fc Wc : ∀ c, Reading L.series ((Ec c).prod A₀)}


open Discount WindowPrice
variable {w : A → ℝ} {Y₁ : Test K A₀} {Yc : ∀ c, Test K (Ec c)}

structure AuxiliaryRows (I : Sector) (Y : Auxiliary.Pool R G) (v : FinPlace K)
    (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ))) (Z : Bands v.resPrime C)
    (e : Ω ≃ α × R) (w : A → ℝ) (d : α → ℝ) (H : ℝ) (j ℓ : ℕ)
    (N : Matrix Ω Λ (𝓞 K)) (z : m → X → Λ → 𝓞 K) (Y₁ : Test K A₀) where
  n : C → Gal(K/ℚ) → Ω → ℕ
  source : C → Gal(K/ℚ) → Λ → ℕ
  p : Ω → Finset Ω
  idx : Ω → ℕ
  logs : Ω → Sweep.Emb K → ℝ
  weights : Λ → ℝ
  level : ℝ
  lower : ℝ
  base : ℝ
  lengths : ∀ c x, (Z.band (place (c,x)).1).len = w x
  empty : ∀ c x o, n (place (c,x)).1 (place (c,x)).2 o = 0
  limit : ∀ z l o, n z l o ≤ j
  limit' : ∀ z l a, source z l a ≤ j
  floor : ∀ a, 0 ≤ d a
  high : ∀ a, d a + H ≤ level
  level_pos : 0 ≤ level
  large : (G:ℝ)^6 < Real.log v.resPrime.val
  before : ∀ o i, (e o).2 < i → e.symm ((e o).1,i) ∈ p o
  pivots : Pivots v.resPrime N p source n
  order : ∀ o, ∀ i ∈ p o, idx i < idx o
  compatible : ∀ o, ∀ i ∈ p o, d (e o).1 ≤ d (e i).1
  predicted : Predicted N p weights logs
  swaps : ∀ k, Swaps (z k)
  size : ∀ k x (σ : Sweep.Emb K) a, ‖σ (z k x a)‖ ≤ Real.exp (weights a+base)
  typed : ∀ k a, A₀.Typed I (fun x => z k x a)
  fits : ∀ o σ, Real.log ℓ ≤ logs o σ + base
  fits' : ∀ o σ, lower ≤ logs o σ + base - Real.log ℓ
  ready : ReadyAt v (Y.reduce K) ℓ j lower
  prefixes : ∀ κ' : ℝ, 0 < κ' → ∀ L' : ScaledModel v κ', ∀ k a,
    see L'.series A₀ level (fun x => modO ℓ (z k x a)) ≤ Y₁.read L'
  inputs : ∀ k, Z.Provided source I level Y₁ (z k)
  known : ∀ κ' : ℝ, 0 < κ' → ∀ L' : ScaledModel v κ',
    lights L' A₀ d 0 (block e N z) ≤ Y₁.read L'

namespace AuxiliaryRows
variable {place Z e} (J : AuxiliaryRows I Y v place Z e w d H j ℓ N z Y₁)

omit [Fintype A] [Fintype C] in
include J in
theorem block_typed (a : α) (k : m) (i : R) :
    A₀.Typed I (block e N z a k i) := form_typed (J.typed k)

def expense (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
    (hh : Antitone h) :=
  Fintype.card m * I.mass * bill D hh Z J.n α w j J.logs ℓ J.base

theorem relative_bill (hk : 0 < κ) :
    bill D hh (Z.relative hk) J.n α w j J.logs ℓ J.base =
      bill D hh Z J.n α w j J.logs ℓ J.base := by
  simp only [bill,unitCost,Credit,relative_length]

#print axioms relative_bill

end AuxiliaryRows

end ErdosWoods.Comparison.Orders.Tree.Polar
