import SpectralControls

/-!
# Absolute costs of graded packet operations

The padded inputs and the frozen outputs cost at most one. The
bounds therefore satisfy exact product and maximum rules, independently
of the numbers of scalar lines on the two sides.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
  {q : X → I → ℕ} {r : X → J → ℕ} {s : X → K → ℕ} {t : X → H → ℕ}
variable {w : AbsoluteValue E ℝ} {d b : ℝ}

namespace Move
variable {R : κ → κ → Prop} {S : μ → μ → Prop} {F : Move A B R} {G : Move C D S}

def Bounded (F : Move A B R) (w : AbsoluteValue E ℝ) (d : ℝ) := Controls w F.L d

theorem Bounded.pair (h : F.Bounded w d) (g : G.Bounded w b) :
    (F.pair G).Bounded w (max d b) := Controls.pair h g

theorem Bounded.rename (h : F.Bounded w d) {i : ν ≃ ι} {k : μ ≃ κ}
    (hi : A.Names C i) (hk : B.Names D k) (hs : ∀ a b, R (k a) (k b) → S a b) :
    (F.rename hi hk hs).Bounded w d := Controls.rename h i k

theorem Bounded.weaken (h : F.Bounded w d) {R' : κ → κ → Prop}
    (hs : ∀ i j, R i j → R' i j) : (F.weaken hs).Bounded w d := h

theorem Bounded.trans {W : Move B D S} (h : F.Bounded w d) (g : W.Bounded w b)
    (hs : Respects R W) : (F.trans W hs).Bounded w (d*b) := Controls.mul h g

theorem bounded_identity (A : Scene E X ι) (R : ι → ι → Prop) :
    (identity A R).Bounded w 1 := Controls.identity w ι

theorem Bounded.extend {m : κ → ℤ} {P : Move A B (below m)}
    (h : P.Bounded w d) (U : Scene E X J) (l : J → ℤ) : (P.extend U l).Bounded w d := by
  have he : max d 1 = d := max_eq_left (Controls.one h)
  exact he ▸ (h.pair (bounded_identity U (fun _ _ => False))).weaken
    (R':=below (Grade.insert m l)) (by
      rintro (i|i) (j|j) hp
      · exact hp
      all_goals exact False.elim hp)

end Move

namespace Process
variable {F : Process A B q r} {G : Process C D s t}

def Bounded (F : Process A B q r) (w : AbsoluteValue E ℝ) (d : ℝ) := F.move.Bounded w d

theorem Bounded.pair (h : F.Bounded w d) (g : G.Bounded w b) :
    (F.pair G).Bounded w (max d b) :=
  (Move.Bounded.pair h g).rename (names_pack_between A C q s) (names_pack_between B D r t)
    (parallel_order F.grade G.grade)

theorem Bounded.add_inputs (h : F.Bounded w d) (s : X → K → ℕ) :
    (F.add_inputs s).Bounded w d := by
  have hh := h
  unfold Bounded at hh
  have hb := hh.pair (Move.bounded_identity (w:=w) (packets E s) (fun _ _ => False))
  rw [max_eq_left (Controls.one hh)] at hb
  exact hb.rename _ _ _

theorem Bounded.serial {G : Process B C s t} (h : F.Bounded w d) (g : G.Bounded w b) :
    (F.serial G).Bounded w (d*b) := by
  have hg : G.staged.Bounded w b := g
  have hr : (F.run G).Bounded w (d*b) :=
    (h.add_inputs s).trans (hg.extend _ _) (G.staged.respects_extend _ _)
  exact hr.rename (Scene.names_self _) (names_pack_assoc _ _ _) (F.order_run G)

#print axioms Bounded.serial
end Process
end ErdosWoods.Comparison.Orders.Filtration
