import SpectralAuxiliaryRows

/-!
# The comparison for the two finite tests in every scaled model
-/

set_option maxHeartbeats 1600000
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

namespace AuxiliaryRows
variable {place Z e} (J : AuxiliaryRows I Y v place Z e w d H j ℓ N z Y₁)

variable [IsGalois ℚ K] [NeZero ℓ] [Nonempty (Fin (G^2))]
  (hx : ∀ c a k i, (Ec c).Typed I (xc c a k i))
  (hM : M.det ≠ 0) (hB' : ∀ a, (B a).det ≠ 0)
  (hcur : ∀ c, Current place Z q I d H c (xc c) (Yc c))
include hr hH hM hB' hcur

theorem positive (hk : 0 < κ) (L : ScaledModel v κ) :
    (∑ c, (((raised (hx c) (Yc c) d (H/2)).read L).cost +
      ((raised J.block_typed Y₁ d (H/2 + rate G * (H/2))).read L).cost -
      Asymptotic.const L.U (J.expense D hh))) +
    (∑ c, (((raised (hx c) (Yc c) d (H/2)).read L).cost +
      ((raised J.block_typed Y₁ d (H/2 + rate G * (H/2))).read L).cost -
      Asymptotic.const L.U (J.expense D hh))) ≤
    ∑ c, (((paired (hx c) J.block_typed M (Yc c) Y₁ d h H).read L).cost +
      ((reverseTest (hx c) J.block_typed M (D c).T (Yc c) Y₁ d h H).read L).cost) := by
  obtain ⟨P',b',T',hT,hB⟩ := J.ready.realize Z L hk J.level
  have h₁ (c : Fin (G^2)) :
      ((Yc c).read L).left (fun _ => A₀) ≤
        (paired (hx c) J.block_typed M (Yc c) Y₁ d h H).read L := by
    refine le_trans ?_ (paired_floor (hx c) J.block_typed M (Yc c) Y₁)
    rw [separate_read]
    exact le_sup_left
  have r := warm D place hh hr hH (Z.relative hk) T' e J.n w
    (fun c x => (Z.relative_length hk _).trans (J.lengths c x)) J.empty J.limit J.floor
    J.high J.large J.before J.pivots J.order J.compatible J.predicted J.swaps J.size
    J.typed J.fits J.fits' (J.prefixes κ hk L)
    (fun k => (J.inputs k).inputs hk hB hT J.level_pos J.limit' le_rfl)
    hB hx hM hB'
    (fun c => test_floor (hx c) J.block_typed M (D c).T)
    (fun c => test_endpoints (hx c) J.block_typed M (D c).T hh hr
      (D c).lower (J.known κ hk L))
    (fun c => current_inputs place Z T' hk hT hB (fun a => add_nonneg (J.floor a) hH)
      (hcur c) (h₁ c))
  rw [J.relative_bill D hh hk] at r
  simp only [read_raised,expense]
  exact r

#print axioms positive

end AuxiliaryRows

end ErdosWoods.Comparison.Orders.Tree.Polar
