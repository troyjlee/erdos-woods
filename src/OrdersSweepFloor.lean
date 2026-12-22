import OrdersSweepCode

/-!
# Price of raising one tap given a prediction and a congruence

The cost is proportional to the depth increment. Only the second moments
of the normalized prediction errors occur in the bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Real
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y] [Nonempty Y]
  {A : Type} [Fintype A]
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X} {I : Sector} {t h : ℝ}

variable {Q : Read L (fun _ => E)}



abbrev see (L : Series u) (E : Env X) (t : ℝ) {B : Type} (f : X → B) :=
  (Read.tap (up t) (fun _ => f) : Read L (fun _ => E))

def tally (L : Series u) (E : Env X) (t : ℝ) (m : ℕ)
    (f : X → 𝓞 K) (p : X → Emb K → ℂ) :=
  Finset.univ.sup fun σ => see L E t (fun x => code m (f x) (p x) σ)

omit [NeZero m] in
theorem floor_bound {f : X → 𝓞 K} {p : X → Emb K → ℂ} {s : Emb K → ℝ}
    (hf : E.Typed I f) (hp : E.Typed I p) (ht : t ≤ h) (hs : ∀ σ, 0 ≤ s σ)
    (hm : ∀ σ, (𝔼 x, ‖residual m (f x) (p x) σ‖ ^ 2) ≤ exp (s σ) ^ 2) :
    (tally L E h m f p).Bound (tally L E t m f p)
      (Asymptotic.const u (I.mass * (h-t) * (∑ σ, (s σ + 7)))) := by
  rw [Finset.mul_sum,map_sum]
  refine Read.bound_finset_sup (fun σ _ => SectorTap.tap_floor_bound L ht (hs σ)
    (fun x => residual m (f x) (p x) σ) ?_ (hm σ))
  intro x y e
  simp only [hf e,hp e]

omit [NeZero m] in
theorem tally_le {f : X → 𝓞 K} {p : X → Emb K → ℂ} (ht : t ≤ h)
    (hf : see L E t f ≤ Q) (hp : see L E h p ≤ Q) :
    tally L E t m f p ≤ Q := by
  refine Finset.sup_le fun σ _ => Read.le_iff.mpr fun W y hy => ?_
  have e := (World.sees_tap.mp (Read.le_iff.mp hp _ _ hy)).2
  have f' := World.sees_tap.mp (Read.le_iff.mp hf _ _ hy)
  exact World.sees_tap.mpr ⟨hy.assigns,f'.2.map₂
    (e.cool (fun _ => by simpa using ht)) (fun _ a b => code m a b σ)⟩

theorem decode {f : X → 𝓞 K} {p : X → Emb K → ℂ}
    (hp : see L E h p ≤ Q) (hr : see L E h (modO m ∘ f) ≤ Q) :
    see L E h f ≤ Q ⊔ tally L E h m f p := by
  refine Read.le_iff.mpr fun W y hy => ?_
  obtain ⟨hx,hc⟩ := World.sees_sup.mp hy
  have h₁ := (World.sees_tap.mp (Read.le_iff.mp hp _ _ hx)).2
  have h₂ := (World.sees_tap.mp (Read.le_iff.mp hr _ _ hx)).2
  have h₃ : W.At (up h) (fun i w => code m (f (y i w)) (p (y i w))) :=
    World.at_pi.mpr fun σ =>
      (World.sees_tap.mp ((World.sees_finset_sup.mp hc).2 σ (Finset.mem_univ _))).2
  refine World.sees_tap.mpr ⟨hx.assigns,((h₁.map₂ h₂ fun _ x z => (x,z)).map₂
    h₃ fun _ a b => (a,b)).of_factors (.of_forall fun i x z eq => ?_)⟩
  obtain ⟨ea,eb⟩ := Prod.mk.inj eq
  obtain ⟨ep,er⟩ := Prod.mk.inj ea
  rw [ep] at eb
  exact recover er eb

theorem price {f : X → 𝓞 K} {p : X → Emb K → ℂ} {s : Emb K → ℝ}
    (hf : E.Typed I f) (hp : E.Typed I p) (ht : t ≤ h) (hs : ∀ σ, 0 ≤ s σ)
    (hm : ∀ σ, (𝔼 x, ‖residual m (f x) (p x) σ‖ ^ 2) ≤ exp (s σ) ^ 2)
    (ha : see L E t f ≤ Q) (hb : see L E h p ≤ Q) (hc : see L E h (modO m ∘ f) ≤ Q) :
    (Q ⊔ see L E h f).Bound Q
      (Asymptotic.const u (I.mass * (h-t) * (∑ σ, (s σ + 7)))) :=
  ((floor_bound hf hp ht hs hm).sup_left Q).mono
    (sup_le le_sup_left (decode hb hc)) (sup_le le_rfl (tally_le ht ha hb))

#print axioms price
end ErdosWoods.Comparison.Orders.Tree.Sweep
