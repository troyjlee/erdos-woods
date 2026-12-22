import SpectralLights

/-!
# Simultaneous earned orders at all batch coordinates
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

def additions (I : Sector) (j : ℕ) (d : α → ℝ)
    (ya : α → m → R → X → 𝓞 K) (A₀ : Env X) (c : Fin (G^2)) (θ : ℝ) :=
  univ.sup fun a => univ.sup fun k => bonuses D place hh Z T I j (d a) (ya a k) A₀ c θ

include hr in
theorem flexible (hd : ∀ a, 0 ≤ d a)
    (he : ∀ a z, (Z.band z).hi*(d a+H) ≤ b.energy)
    (hy : ∀ a k i, A₀.Typed I (ya a k i)) :
    Adjustable (V ⊔ lights L A₀ d (H/2) ya) (additions D place hh Z T I j d ya A₀ c) := by
  refine Adjustable.list univ _ fun a _ => Adjustable.list univ _ fun k _ => ?_
  exact adjust_bonus D place hh hr Z T (hd a) (he a) (hy a k) (lit.mp le_sup_right a k)

theorem guaranteed (hd : ∀ a, 0 ≤ d a)
    (he : ∀ a z, (Z.band z).hi*(d a+H) ≤ b.energy)
    (hx : ∀ a k i, E.Typed I (xa a k i)) (hy : ∀ a k i, A₀.Typed I (ya a k i))
    (hz : ∀ a, (B a).det ≠ 0) (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (ha : ∀ a k, Endpoints M (D c).T h (d a) H
      (fromLeft X (xa a k)) (fromRight U (ya a k)) F W)
    (hm : ∀ a k, Marked place Z T q I j (d a+H) c (fromLeft X (xa a k)) F) :
    Earned F W (additions D place hh Z T I j d ya A₀ c 1) := by
  refine Earned.list univ _ fun a _ => Earned.list univ _ fun k _ => ?_
  exact earn_bonus D place hh Z T (hd a) (he a) (hx a k) (hy a k) hz hp (ha a k) (hm a k)

def initial (I : Sector) (j : ℕ) (d : α → ℝ)
    (ya : α → m → R → X → 𝓞 K) (V : Reading L.series A₀) :=
  Adjustable.combined (V ⊔ lights L A₀ d (H/2) ya)
    (additions D place hh Z T I j d ya A₀)

theorem initial_le {V' : Reading L.series A₀} :
    initial D place hh Z T I j d ya V ≤ V' ↔
    (V ⊔ lights L A₀ d (H/2) ya) ≤ V' ∧
    ∀ c a k, bonuses D place hh Z T I j (d a) (ya a k) A₀ c
      (Adjustable.fraction (Fin (G^2))) ≤ V' := by
  simp only [initial,Adjustable.combined,Adjustable.joinedList,additions,
    sup_le_iff,Finset.sup_le_iff,mem_univ,forall_const]

#print axioms flexible
#print axioms guaranteed

end ErdosWoods.Comparison.Orders.Tree.Polar
