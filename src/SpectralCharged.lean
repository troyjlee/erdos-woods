import SpectralAdditions

/-!
# Averaged forward and reverse prices over an arbitrary common auxiliary sweep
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
  {A C : Type} [Fintype A]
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

variable {Uc : Fin (G^2) → Type} [∀ c, Fintype (Uc c)] [∀ c, Nonempty (Uc c)]
   {Ec : ∀ c, Env (Uc c)}
   {xc : ∀ c, α → m → R → Uc c → 𝓞 K}
   {Vc : ∀ c, Reading L.series (Ec c)}
   {Fc Wc : ∀ c, Reading L.series ((Ec c).prod A₀)}

include hr in
theorem charged [Nonempty (Fin (G^2))]
    (hd : ∀ a, 0 ≤ d a) (he : ∀ a z, (Z.band z).hi*(d a+H) ≤ b.energy)
    (hx : ∀ c a k i, (Ec c).Typed I (xc c a k i)) (hy : ∀ a k i, A₀.Typed I (ya a k i))
    (hM : M.det ≠ 0) (hz : ∀ a, (B a).det ≠ 0) (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (hb : ∀ c, Middle (Fc c) (Wc c)
      ((Vc c).left (fun _ => A₀) ⊔ V.right (fun _ => Ec c)))
    (ha : ∀ c a k, Endpoints M (D c).T h (d a) H
      (fromLeft X (xc c a k)) (fromRight (Uc c) (ya a k)) (Fc c) (Wc c))
    (hm : ∀ c a k, Marked place Z T q I j (d a+H) c (fromLeft X (xc c a k)) (Fc c))
    {V' : Reading L.series A₀} {price : Asymptotic L.U}
    (hstep : V'.cost ≤ (initial D place hh Z T I j d ya V).cost + price) :
    (∑ c, ((Vc c ⊔ lights L (Ec c) d (H/2) (xc c)).cost + V'.cost - price)) +
    (∑ c, ((Vc c ⊔ lights L (Ec c) d (H/2) (xc c)).cost + V'.cost - price)) ≤
    ∑ c, ((Fc c).cost + (Wc c).cost) :=
  polarize_sweep (fun c => center D hM (hb c) (ha c))
    (fun c => guaranteed D place hh Z T hd he (hx c) hy hz hp (ha c) (hm c))
    (fun _ => flexible D place hh hr Z T hd he hy) hstep

#print axioms charged

end ErdosWoods.Comparison.Orders.Tree.Polar
