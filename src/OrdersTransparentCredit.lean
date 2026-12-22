import OrdersPrepare

/-!
# Lower credit for a reading observed under a transparent shadow
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Shadow
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal Cone ProbeCalculus SectorTap
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {D X : Type} [Finite D] [Nonempty D] [Finite X] [Nonempty X]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {A : Env X} {B : Env D}
variable {c : Cut} {J S : Type} [Fintype J] [Finite S]
variable {H R ℓ ε : ℝ} {r : J → ℝ}
variable {b : Module.Basis S ℤ (𝓞 K)}
variable {f : X → J → 𝓞 K}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {E : Env Y} {F : Env Z} {p q γ θ : ℝ}

theorem Transparent.difference
    {R₀ : Reading L (A.prod B)} (h : Transparent A B R₀ p γ)
    (T T' : Reading L A) :
    T.cost - T'.cost ≤ ((T.left (fun _ => B) ⊔ R₀).cost -
      (T'.left (fun _ => B) ⊔ R₀).cost) + Asymptotic.const u γ := by
  obtain ⟨h₁,_⟩ := h.estimate T
  obtain ⟨_,h₂⟩ := h.estimate T'
  rw [map_add] at h₂
  refine le_trans ?_ (add_le_add (sub_le_sub h₁ h₂) le_rfl)
  exact le_of_eq (by abel)

theorem Transparent.credit
    {R₀ : Reading L (A.prod B)} (h : Transparent A B R₀ p γ)
    (T : Reading L A) :
    R₀.cost + T.cost ≤ (R₀ ⊔ T.left (fun _ => B)).cost + Asymptotic.const u γ := by
  have ht := h.difference T ⊥
  unfold Read.left at ht ⊢
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq,
    Read.cost_bot, sub_zero, sup_comm] at ht
  exact (add_le_add (le_refl _) ht).trans (le_of_eq (by abel))

theorem total_pi {J : Type} [Fintype J] {X : J → Type} [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] (L : Series u) (A : ∀ i, Env (X i)) (H : ℝ) :
    (total L (Env.pi A) H).cost = ∑ i, (total L (A i) H).cost := by
  let R (i : J) : Read L (fun _ => A i) := total L (A i) H
  refine Eq.trans (congrArg Read.cost ?_) (Read.cost_pi R)
  apply le_antisymm
  · refine Read.le_iff.mpr fun W w hw => World.sees_tap.mpr ⟨hw.assigns,
      World.at_pi.mpr fun i => ?_⟩
    have hl : (Env.pi A).Local (A i) (fun x => x i) := fun _ _ _ h => h i
    exact (World.sees_tap.mp ((World.sees_comap (.of_forall fun _ => hl)).mp
      ((World.sees_finset_sup.mp hw).2 i (Finset.mem_univ _))).2).2
  · refine Read.le_iff.mpr fun W w hw => World.sees_finset_sup.mpr ⟨hw.assigns,
      fun i _ => ?_⟩
    have hl : (Env.pi A).Local (A i) (fun x => x i) := fun _ _ _ h => h i
    refine (World.sees_comap (.of_forall fun _ => hl)).mpr ⟨hw.assigns,
      World.sees_tap.mpr ⟨hw.assigns.map (.of_forall fun _ => hl),?_⟩⟩
    exact (World.at_pi.mp (World.sees_tap.mp hw).2) i

end ErdosWoods.Comparison.Orders.Tree.Shadow
