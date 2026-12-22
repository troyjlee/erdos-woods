import SpectralMeasuredZero
import SpectralRemoveSetup

/-!
# Normalize the measured comparison by sector, histories and batch mass
-/

set_option maxHeartbeats 1000000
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

variable [Profiles] (P : System K) (h₀ : ∀ c, (Yc c).Pure) (h₁ : Y₁.Pure)
include h₀ h₁

open scoped BigOperators
variable [Nonempty m] [Nonempty α] {v₀ σ : ℝ}

theorem normalized
    (hfee : ∑ o, Z.unitCost J.n J.logs ℓ J.base o =
      Fintype.card α * (Fintype.card R * v₀ + σ)) :
    let a : ℝ := Fintype.card m * I.mass * Fintype.card α
    Balanced (Fintype.card R) v₀ (rate G * (H/2)) σ
      (fun c => (P.C.cost (outbound (hx c) M (Yc c) d h) - P.C.cost (Yc c))/a)
      (fun c => (P.C.cost (raised (hx c) (Yc c) d (H/2)) - P.C.cost (Yc c))/a)
      (fun _ => (P.C.cost (raised J.block_typed Y₁ d (H/2 + rate G * (H/2))) - P.C.cost Y₁)/a)
      (fun _ => (P.C.cost (raised J.block_typed Y₁ d H) - P.C.cost Y₁)/a)
      (fun c => (P.C.cost (reverseTest (hx c) J.block_typed M (D c).T (Yc c) Y₁ d h H) -
        (P.C.cost (Yc c) + P.C.cost Y₁))/a)
      (fun c => (D c).jetTotal w j + (D c).resTotal Y c hh) := by
  intro a
  have ha : 0 < a := by unfold a;have := I.mass_pos;positivity
  refine Balanced.normalize ha (fun c => P.C.cost (Yc c)) (P.C.cost Y₁) (J.expense D hh) ?_
    (J.measured D hh hr hH hx hM hB' hcur P h₀ h₁)
  rw [expense,bill,hfee,saving,Fintype.expect_eq_sum_div_card]
  unfold rate Adjustable.fraction a
  ring

#print axioms normalized

end AuxiliaryRows

end ErdosWoods.Comparison.Orders.Tree.Polar
