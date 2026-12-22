import OrdersTransparentCredit

/-!
# Removing the opposite shadow registers

Compare the old packet (base and old shadows) and independent new
digits with the new packet (base and digits with new shadows).
The common alphabet contains all four factors. Both shadow tariffs
are errors on increments; their absolute base prices cancel.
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

variable {V T : Reading L (A.prod B)} {U Q : Reading L ((A.prod E).prod F)}
  {G : Reading L E}

abbrev pool (A : Env X) (B : Env D) (E : Env Y) (F : Env Z) :=
  ((A.prod B).prod E).prod F

def interchange : ((X × D) × Y) × Z ≃ ((X × Y) × Z) × D where
  toFun v := (((v.1.1.1,v.1.2),v.2),v.1.1.2)
  invFun v := (((v.1.1.1,v.2),v.1.1.2),v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite X] [Nonempty X] [Finite D] [Nonempty D] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] in
theorem interchange_ok (A : Env X) (B : Env D) (E : Env Y) (F : Env Z) :
    (pool A B E F).IsIso (((A.prod E).prod F).prod B) interchange :=
  fun _ _ _ => ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
    fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩

def before (V : Reading L (A.prod B)) (G : Reading L E) (Q : Reading L ((A.prod E).prod F)) :
    Reading L (pool A B E F) :=
  (Read.prod V G).left (fun _ => F) ⊔ pull Q (liftMap Env.local_fst E)

def after (T : Reading L (A.prod B)) (U : Reading L ((A.prod E).prod F)) :
    Reading L (pool A B E F) :=
  (U.left (fun _ => B) ⊔ pull T (Env.local_fst.comp Env.local_fst)).comap
    (fun _ => interchange)

theorem restored (h : Transparent A B T p γ) (k : Transparent (A.prod E) F Q q θ)
    (w : ℝ)
    (hc : (before V G Q).cost ≤ (after T U).cost + Asymptotic.const u w) :
    V.cost - T.cost + G.cost ≤ U.cost - Q.cost + Asymptotic.const u (w + γ + θ) := by
  have ha := (h (Env.local_fst.comp Env.local_fst) U).2
  have hb := (k (liftMap Env.local_fst E) (Read.prod V G)).1
  have ht := (h.estimate ⊥).1
  have hq := (k.estimate ⊥).2
  rw [Read.prod_cost] at hb
  unfold after before at hc
  rw [Read.cost_comap (.of_forall fun _ => interchange_ok A B E F)] at hc
  rw [Read.cost_bot,zero_add,Read.left,Read.comap_bot (.of_forall fun _ => Env.local_fst),
    bot_sup_eq] at ht hq
  rw [map_add] at ha hq
  rw [map_add,map_add]
  have hp := ((hb.trans hc).trans (add_le_add ha (le_refl _)))
  apply sub_nonpos.mp
  exact le_trans (le_of_eq (by abel)) (sub_nonpos.mpr
    (add_le_add (sub_le_sub hp ht) hq))

#print axioms restored
end ErdosWoods.Comparison.Orders.Tree.Shadow
