import OrdersArms

/-!
# Lower bounds for non-fresh convolution outputs

The difference of the old and fresh vectors is charged once at the
input height. Conditioning on that difference recovers the two
outputs simultaneously. This gives the deficit bound with no
independence assumption on the coordinates within either vector.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

namespace Move.Arms

variable (P : Arms A a n F) (R : Arms B a n F)

theorem replace_le (ht : 0 ≤ t) :
    (R.mixed L t).right (fun _ => A) ≤
      (P.mixed L t).left (fun _ => B) ⊔ (P.diff R).read L (3*t) := by
  apply Read.le_iff.mpr
  intro W x hx
  rw [World.sees_sup,Read.left,World.sees_comap (Eventually.of_forall fun _ => Env.local_fst),
    sees_mixed,sees_read] at hx
  rw [Read.right,World.sees_comap (Eventually.of_forall fun _ => Env.local_snd),
    sees_mixed]
  obtain ⟨⟨ha,hp,H⟩,_,hd⟩ := hx
  have hr := (World.assigns_prod.mp ha).2
  refine ⟨ha,hr,fun k => ?_⟩
  exact Move.replace (P.floor hp false) (P.floor hp true)
    (R.floor hr false) (R.floor hr true) ht (hd false) (hd true) k (H k)

omit [Finite F] in
theorem recover_le :
    (P.read L t).left (fun _ => B) ≤
      (P.diff R).read L t ⊔ (R.read L t).right (fun _ => A) := by
  apply Read.le_iff.mpr
  intro W x hx
  rw [World.sees_sup,Read.right,World.sees_comap (Eventually.of_forall fun _ => Env.local_snd),
    sees_read,sees_read] at hx
  rw [Read.left,World.sees_comap (Eventually.of_forall fun _ => Env.local_fst),
    sees_read]
  obtain ⟨⟨ha,hd⟩,_,_,hr⟩ := hx
  refine ⟨ha,(World.assigns_prod.mp ha).1,fun c => ?_⟩
  refine ((hd c).add (hr c)).congr (Eventually.of_forall fun i => ?_)
  exact funext fun w => sub_add_cancel _ _

theorem cost_replace (L : Series u) (ht : 0 ≤ t) :
    (P.read L (3*t)).cost + (R.mixed L t).cost ≤ (P.mixed L t).cost +
      Asymptotic.const u (a.ω * (3*t) * (2*n) * Real.log (Nat.card F)) :=
  backlink (P.replace_le R ht)
    ((P.recover_le R).trans (sup_le_sup le_sup_right le_rfl))
    (((P.diff R).cost_le (by positivity)).mono le_rfl bot_le)

theorem segre (h : Segre.Saturated L) (ht : 0 ≤ t) :
    (P.read L (3*t)).cost -
      Asymptotic.const u (a.ω * (3*t) * (2*n) * Real.log (Nat.card F)) +
      Asymptotic.const u (t * a.ω * Real.log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*a.η) - Real.sqrt (2*n))) ≤ (P.mixed L t).cost := by
  rw [sub_add_eq_add_sub,sub_le_iff_le_add]
  exact le_trans (add_le_add le_rfl (h a n F t ht)) (P.cost_replace (fresh a n F) L ht)

theorem conditional (h : Segre.Saturated L) (C : Reading L A) (ht : 0 ≤ t) :
    (C ⊔ P.read L (3*t)).cost -
      Asymptotic.const u (a.ω * (3*t) * (2*n) * Real.log (Nat.card F)) +
      Asymptotic.const u (t * a.ω * Real.log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*a.η) - Real.sqrt (2*n))) ≤ (C ⊔ P.mixed L t).cost := by
  let R := fresh a n F
  rw [sub_add_eq_add_sub,sub_le_iff_le_add]
  refine le_trans (add_le_add le_rfl (h a n F t ht)) ?_
  rw [← taps_fresh]
  apply backlink (D:=R.read L (3*t)) (E:=(P.diff R).read L (3*t))
  · rw [Read.left,Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
    exact (P.replace_le R ht).trans (sup_le_sup le_sup_right le_rfl)
  · rw [Read.left,Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst),
      Read.left,Read.comap_sup (Eventually.of_forall fun _ => Env.local_fst)]
    exact sup_le (le_trans le_sup_left (le_trans le_sup_left le_sup_left))
      ((P.recover_le R).trans (sup_le_sup le_sup_right le_rfl))
  · exact ((P.diff R).cost_le (by positivity)).mono le_rfl bot_le

#print axioms conditional
end Move.Arms
end ErdosWoods.Comparison.Orders.Tree
