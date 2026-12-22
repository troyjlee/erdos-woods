import SpectralAuxiliaryPrice

/-!
# The measured forward and reverse comparison at positive scale
-/

set_option maxHeartbeats 1400000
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

variable [IsGalois ℚ K] [NeZero ℓ] [Nonempty (Fin (G^2))]

include hr hH in
theorem warm (w : A → ℝ)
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
    (hB : Z.Budgeted T (Y.reduce K) ℓ j level lower)
    (hx : ∀ c a k i, (Ec c).Typed I (xc c a k i))
    (hM : M.det ≠ 0) (hB' : ∀ a, (B a).det ≠ 0)
    (hfloor : ∀ c, Middle (Fc c) (Wc c)
      ((Vc c).left (fun _ => A₀) ⊔ V.right (fun _ => Ec c)))
    (hend : ∀ c a k, Endpoints M (D c).T h (d a) H
      (fromLeft X (xc c a k)) (fromRight (Uc c) (block e N z a k)) (Fc c) (Wc c))
    (hmark : ∀ c a k, Marked place Z T q I j (d a+H) c (fromLeft X (xc c a k)) (Fc c)) :
    (∑ c, ((Vc c ⊔ lights L (Ec c) d (H/2) (xc c)).cost +
      (V ⊔ lights L A₀ d (H/2 + rate G * (H/2)) (block e N z)).cost -
      Asymptotic.const L.U (Fintype.card m * I.mass * bill D hh Z n α w j logs ℓ base))) +
    (∑ c, ((Vc c ⊔ lights L (Ec c) d (H/2) (xc c)).cost +
      (V ⊔ lights L A₀ d (H/2 + rate G * (H/2)) (block e N z)).cost -
      Asymptotic.const L.U (Fintype.card m * I.mass * bill D hh Z n α w j logs ℓ base))) ≤
    ∑ c, ((Fc c).cost + (Wc c).cost) := by
  have hstep := auxiliary_price D place hh hr hH Z T e n w hle hz hn hd high hp hprev
    hw hi ho hs hf hy ht hc hl hb ha hB
  have he (a z) : (Z.band z).hi*(d a+H) ≤ b.energy :=
    (mul_le_mul (Band.le_iff.mp (Z.under z)).2 (high a)
      (add_nonneg (hd a) hH) (Z.base.hi_pos.le)).trans hB.energy
  exact charged D place hh hr Z T hd he hx (fun _ k _ => form_typed (ht k)) hM hB' hp
    hfloor hend hmark hstep

#print axioms warm

end ErdosWoods.Comparison.Orders.Tree.Polar
