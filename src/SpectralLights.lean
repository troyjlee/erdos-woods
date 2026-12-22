import SpectralOfferSupply

/-!
# Literal readings for all tensor histories and batch coordinates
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

def lights (L : ScaledModel v κ) (E : Env U) (d : α → ℝ) (H : ℝ)
    (xa : α → m → R → U → 𝓞 K) :=
  univ.sup fun a => univ.sup fun k => listen L.series E (d a + H) (xa a k)

omit [LinearOrder R] in
theorem lit : lights L E d H xa ≤ V₀ ↔
    ∀ a k i, xa a k i ∈ visible (𝓞 K) V₀ (d a + H) := by
  simp only [lights,Finset.sup_le_iff,mem_univ,forall_const,listens]

omit [LinearOrder R] in
theorem light_left :
    (lights L E d H xa).left (fun _ => A₀) =
      lights L (E.prod A₀) d H (fun a k => fromLeft X (xa a k)) := by
  simp only [lights,listen,Read.left,
    Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
    see,Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  rfl

omit [LinearOrder R] in
theorem light_right :
    (lights L A₀ d H ya).right (fun _ => E) =
      lights L (E.prod A₀) d H (fun a k => fromRight U (ya a k)) := by
  simp only [lights,listen,Read.right,
    Read.comap_finset_sup (.of_forall fun _ => Env.local_snd),
    see,Read.comap_tap (.of_forall fun _ => Env.local_snd)]
  rfl

omit [Fintype A] in
theorem center (hm : M.det ≠ 0)
    (hb : Middle F W (V₀.left (fun _ => A₀) ⊔ V.right (fun _ => E)))
    (ha : ∀ a k, Endpoints M (D c).T h (d a) H
      (fromLeft X (xa a k)) (fromRight U (ya a k)) F W) :
    Middle F W ((V₀ ⊔ lights L E d (H/2) xa).left (fun _ => A₀) ⊔
      (V ⊔ lights L A₀ d (H/2) ya).right (fun _ => E)) := by
  rw [Read.left,Read.right,Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_sup (.of_forall fun _ => Env.local_snd),sup_sup_sup_comm]
  refine hb.both ?_
  change Middle F W ((lights L E d (H/2) xa).left (fun _ => A₀) ⊔
    (lights L A₀ d (H/2) ya).right (fun _ => E))
  rw [light_left,light_right]
  exact Middle.both (Middle.list _ _ fun a _ => Middle.list _ _ fun k _ =>
    ((ha a k).midpoint hm (D c).regular).mono le_sup_left)
    (Middle.list _ _ fun a _ => Middle.list _ _ fun k _ =>
    ((ha a k).midpoint hm (D c).regular).mono le_sup_right)

#print axioms center

end ErdosWoods.Comparison.Orders.Tree.Polar
