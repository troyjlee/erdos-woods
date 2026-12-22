import OrdersFourPrices

/-!
# Coupling a raw computation to independent field calculations

The right side contains one full field tree for each local factor.
The link tariff may be large. Its value cancels by decoding the
linked inputs after supplying auxiliary readings on the right.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]

namespace Spectrum
variable (P : Spectrum L I H V)


structure Tether (P : Spectrum L I H V) (A : Env X) where
  ground : Reading L A
  link : Reading L (A.prod P.env)
  price : Asymptotic u
  bill : link.UB ⊥ price

namespace Tether
variable {P} (R : Tether P A)

def includeBoth (U : Reading L P.env) : Reading L (A.prod P.env) :=
  R.ground.prod U ⊔ R.link

theorem interp {X Y Z : Reading L P.env} (q : Read.Interp (1/2) X Y Z) :
    Read.Interp (1/2) (R.includeBoth X) (R.includeBoth Y) (R.includeBoth Z) :=
  ((Read.interp_refl _ _).sup (q.comap (Eventually.of_forall fun _ => Env.local_snd))).sup
    (Read.interp_refl _ _)

def fixed (c : ℝ) : Asymptotic u :=
  R.ground.cost + (P.tune c 0 0).cost + R.price

theorem drive_cost (hh : 0 ≤ H+c) (hd : 0 ≤ d) (hb : b ≤ d) :
    (R.includeBoth (P.tune c d b)).cost ≤
      R.fixed c + Asymptotic.const u (d*P.rate-b*P.slope) := by
  have h := (R.bill.sup_left (R.ground.prod (P.tune c d b))).cost
  rw [sup_bot_eq,Read.prod_cost,P.tune_cost hh hd hb] at h
  exact h.trans_eq (by unfold fixed; abel)

theorem heard_cost (S : Reading L A) :
    (S.prod (P.tune c 0 0) ⊔ R.link).cost ≤
      R.fixed c + (S.cost - R.ground.cost) := by
  have h := (R.bill.sup_left (S.prod (P.tune c 0 0))).cost
  rw [sup_bot_eq,Read.prod_cost] at h
  exact h.trans_eq (by unfold fixed; abel)

def Decodes (c t : ℝ) (ε : Asymptotic u) : Prop :=
  ∃ (J : Reading L A) (D : Reading L P.env),
    R.ground.cost + R.price ≤ J.cost + ε ∧
    J.left (fun _ => P.env) ≤
      R.includeBoth (P.play c c 0 t) ⊔ D.right (fun _ => A)

theorem bottom {ε : Asymptotic u} (hh : 0 ≤ H) (hc : 0 ≤ c)
    (enough : R.Decodes c t ε) :
    R.fixed c + Asymptotic.const u (c*P.rate) + (P.debit t - ε) ≤
      (R.includeBoth (P.play c c 0 t)).cost := by
  obtain ⟨J,D,hj,hd⟩ := enough
  have hs : (P.play c c 0 t).right (fun _ => A) ≤ R.includeBoth (P.play c c 0 t) :=
    le_sup_of_le_left le_sup_right
  have h₀ := Read.cost_decouple hs D hd
  rw [P.play_cost hh hc] at h₀
  refine le_trans ?_ h₀
  unfold fixed
  apply le_of_add_le_add_right (a:=ε)
  convert add_le_add hj (le_refl ((P.tune c 0 0).cost + Asymptotic.const u (c*P.rate) +
    P.debit t)) using 1 <;> abel

#print axioms bottom
end Tether
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
