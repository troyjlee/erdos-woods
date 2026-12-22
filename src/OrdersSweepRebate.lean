import OrdersSweepProjection

/-!
# Decoupling the one-coordinate sweep

A list of extra readings recovered on independent noise is subtracted
from the entropy bound. This works with an arbitrary starting context
and arbitrary extra readings on the noise.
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


variable {w : A → ℝ} {q : ℝ} {D : Emb K → ℝ} {y : X → A → 𝓞 K}
  {r : X → 𝓞 K} {z : Y → 𝓞 K}

variable {G : Env Y} {S : Reading L G}


def pool (Q : Reading L E) (U : Reading L G) :=
  Q.left (fun _ => G) ⊔ U.right (fun _ => E)

def step (Q : Reading L E) (m : ℕ) (G : Env Y) (t h : ℝ) (r : X → 𝓞 K) (z : Y → 𝓞 K) :=
  pool Q (see L G t z) ⊔ see L (E.prod G) h (noisy m r z)

omit [NumberField K] [NeZero m] in
theorem floor (G : Env Y) (z : Y → 𝓞 K) (m : ℕ) (hr : see L E t r ≤ Q) :
    see L (E.prod G) t (noisy m r z) ≤ pool Q (see L G t z) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hl,hu⟩ := World.sees_sup.mp hx
  have h₁ := (World.sees_tap.mp (Read.le_iff.mp hr _ _ (World.sees_left.mp hl).2)).2
  have h₂ := (World.sees_tap.mp (World.sees_right.mp hu).2).2
  exact World.sees_tap.mpr ⟨hx.assigns,h₁.map₂ h₂ (fun _ a b => a+m*b)⟩

omit [NumberField K] [NeZero m] [Fintype X] [Nonempty X] [Nonempty Y] [Fintype Y] in
theorem residue (x : X × Y) : modO m (noisy m r z x) = modO m (r x.1) := by
  have hz : modO (K:=K) m m = 0 := modO_eq_zero.mpr dvd_rfl
  simp only [noisy,map_add,map_mul,hz,zero_mul,add_zero]

omit [NumberField K] [NeZero m] in
theorem split (m : ℕ) (hS : S.right (fun _ => E) ≤ step Q m G t h r z) :
    (Q ⊔ see L E h r).cost + S.cost ≤ (step Q m G t h r z).cost := by
  refine Read.cost_decouple hS (see L G h z) ?_
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hx
  obtain ⟨h₃,h₄⟩ := World.sees_sup.mp h₁
  have he := (World.sees_left.mp (World.sees_sup.mp h₃).1).2
  have h₅ := (World.sees_tap.mp h₄).2.map₂
    (World.sees_tap.mp (World.sees_right.mp h₂).2).2 (fun _ a b => a-m*b)
  refine World.sees_left.mpr ⟨hx.assigns,World.sees_sup.mpr ⟨he,World.sees_tap.mpr
    ⟨he.assigns,?_⟩⟩⟩
  simpa only [noisy,add_sub_cancel_right] using h₅

theorem Forecast.deduct (F : Forecast y r w D)
    (hf : Swaps y) (hy : ∀ x (σ : Emb K) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (hz : ∀ x (σ : Emb K), ‖σ (z x)‖ ≤ exp (D σ + q - log m))
    (hr : E.Typed I r) (hp : E.Typed I F.predict) (hw : G.Typed I z)
    (ht : t ≤ h) (hc : ∀ σ, log m ≤ D σ + q)
    (hl : see L E t r ≤ Q) (ha : see L E h F.predict ≤ Q) (hb : see L E h (modO m ∘ r) ≤ Q)
    (hS : S.right (fun _ => E) ≤ step Q m G t h r z) {d : ℝ}
    (he : (see L G t z).cost + Asymptotic.const u d ≤ S.cost) :
    (Q ⊔ see L E h r).cost ≤ Q.cost +
      Asymptotic.const u (I.mass * (h-t) * (∑ σ, (D σ + q - log m + 10)) - d) := by
  have hP : see L (E.prod G) h (F.predict ∘ Prod.fst) ≤ pool Q (see L G t z) := by
    refine Read.le_iff.mpr fun W x hx => ?_
    exact World.sees_tap.mpr ⟨hx.assigns,(World.sees_tap.mp
      (Read.le_iff.mp ha _ _ (World.sees_left.mp (World.sees_sup.mp hx).1).2)).2⟩
  have hR : see L (E.prod G) h (modO m ∘ noisy m r z) ≤ pool Q (see L G t z) := by
    refine Read.le_iff.mpr fun W x hx => ?_
    have a := (World.sees_tap.mp
      (Read.le_iff.mp hb _ _ (World.sees_left.mp (World.sees_sup.mp hx).1).2)).2
    refine World.sees_tap.mpr ⟨hx.assigns,?_⟩
    simpa only [Function.comp_apply,residue] using a
  have hs := (add_le_add_right he _).trans ((split m hS).trans
    (F.entropy hf hy hz hr hp hw ht hc (floor G z m hl) hP hR).cost)
  rw [pool,Read.cost_prod] at hs
  rw [map_sub,← add_sub_assoc,le_sub_iff_add_le]
  exact le_of_add_le_add_right (by simpa only [add_comm, add_left_comm, add_assoc] using hs :
    _ + (see L G t z).cost ≤ _ + (see L G t z).cost)

#print axioms Forecast.deduct
end ErdosWoods.Comparison.Orders.Tree.Sweep
