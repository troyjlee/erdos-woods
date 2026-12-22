import OrdersShadowRecovery

/-!
# Cancellation of the register charge

The lower estimate is independent of the precision loss in casting.
Thus a whole expression in the original variables may be evaluated
in the extended environment without paying for the register twice.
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

variable [Fact (¬ CountableInterFilter u.toFilter)]

def record (T : Reading L A) (c : Cut) (b : Module.Basis S ℤ (𝓞 K))
    (f : X → J → 𝓞 K) (r : J → ℝ) (H : ℝ) : Reading L (shadowEnv A c S r) :=
  T.left (fun _ => Env.atom c.J (Box S r)) ⊔ signal _ L c H (gap b f)

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem total_cost (L : Series u) (c : Cut) (D : Type) [Finite D] [Nonempty D]
    (ht : 0 ≤ H) :
    (total L (Env.atom c.J D) H).cost = Asymptotic.const u (amount c H D) := by
  simp [total,amount,Read.cost_tap_atom,Asymptotic.mk_const,max_eq_left ht]

theorem lower (T : Reading L A) (b : Module.Basis S ℤ (𝓞 K))
    (ht : 0 ≤ H) (tf : A.Typed c.I f) :
    T.cost + Asymptotic.const u (amount c H (Box S r)) ≤ (record T c b f r H).cost := by
  rw [←total_cost L c _ ht]
  exact Read.cost_decouple' le_sup_left (total L A H)
    ((reveals L b ht tf).trans (sup_le_sup_right le_sup_right _))

theorem upper (T : Reading L A) (b : Module.Basis S ℤ (𝓞 K))
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    (record T c b f (wide r ℓ) H).cost ≤
     T.cost + Asymptotic.const u (amount c H (Box S (wide r ℓ)) + charge J S c H R ℓ) := by
  have h := ((rate L b ht hR hℓ hf hr hub hx).sup_left
    (T.left (fun _ => Env.atom c.J (Box S (wide r ℓ))))).cost
  rw [sup_bot_eq,Read.cost_left] at h
  exact h

theorem fresh (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    SectorTap.Extension A Prod.fst (signal (shadowEnv A c S (wide r ℓ)) L c H (gap b f))
      (charge J S c H R ℓ) := by
  have hu := rate L b ht hR hℓ hf hr hub hx
  have hd := reveals (r:=wide r ℓ) L b ht hf
  refine ⟨Env.local_fst,fun h => ?_,fun h => ?_⟩
  · simpa only [total_cost L c _ ht,map_add,add_sub_cancel_left] using Read.ub_fresh hu hd h
  · simpa only [total_cost L c _ ht,map_add,add_sub_cancel_left] using
      Read.bound_fresh hu.bound hd h

#print axioms fresh
end ErdosWoods.Comparison.Orders.Tree.Shadow
