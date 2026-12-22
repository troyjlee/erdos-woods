import OrdersShadowTap

/-!
# Price of an integral gate mask

At a wider aperture, the exact neutral shadow has a uniformly bounded
excess price. Only the comparison proof uses an auxiliary narrower box.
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

def wide (r : J → ℝ) (ℓ : ℝ) := fun j => r j+ℓ+ℓ+ℓ

variable [Fact (¬ CountableInterFilter u.toFilter)]

theorem rate (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    (signal (shadowEnv A c S (wide r ℓ)) L c H (gap b f)).UB ⊥
      (Asymptotic.const u (amount c H (Box S (wide r ℓ)) + charge J S c H R ℓ)) := by
  let E := shadowEnv A c S (wide r ℓ)
  have hfp : E.Typed c.I (fun y => f y.1) := fun _ _ h => hf h.1
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c:=c) L b le_rfl ht hR hℓ hfp hr hub
    (fun z => hx z.1)
  let T := fun j => r j + ℓ + ℓ
  let g (w : Y × Box S T) := Box.val b w.2
  let v (w : Y × Box S T) := g w - Box.val b (proj w).2
  have hv : (shadowEnv B c S T).Typed c.J v := by
    intro w w' h
    unfold v g
    rw [h.2 le_rfl,(k.loc h).2 le_rfl]
  have hu := narrow_bound (L:=L) (r:=T) (p:=proj) (g:=g) b
    (fun j => add_nonneg (add_nonneg (hr j) hℓ) hℓ) hℓ ht
    (fun z => Box.val_bound b z.2) hv
  rw [charge, ← add_assoc, map_add]
  refine k.ub ((hu.sup_right e).mono (Read.le_iff.mpr fun W t ht' => ?_)
    (sup_le_sup_right bot_le _))
  obtain ⟨hs',he⟩ := World.sees_sup.mp ht'
  obtain ⟨ha,hat⟩ := World.sees_tap.mp hs'
  refine k.sees.mpr ⟨ha,(sees_signal (gap_typed b hf)).mpr ⟨ha.map k.loc_ev, ?_⟩⟩
  intro j
  have htv : W.HasTapMod c H 0 (fun i w => v (t i w) j) :=
    World.hasTapMod_of_at ((ha.typed (.of_forall fun _ => hv.mono c.le)).map fun _ z => z j)
      (ha.zero.map fun _ z => v z j) (hat.map fun _ z => z j) (by simp)
  refine ((hs W t he j).add htv).neg.congr (.of_forall fun _ => funext fun _ => ?_)
  simp [gap, v, g, ← add_sub_assoc]

end ErdosWoods.Comparison.Orders.Tree.Shadow
