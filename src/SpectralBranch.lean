import SpectralCosts
import SpectralRoute

/-!
# Absolute costs at sources, sinks and isolated splits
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

namespace Process

theorem fresh_bound (w : AbsoluteValue E ℝ) (q : X → I → ℕ) :
    (fresh E q).Bounded w 1 :=
  (Move.bounded_identity (w:=w) _ (fun _ _ => False)).rename (Scene.names_self _)
    (Scene.names_comm _ _) (fun _ _ => False.elim)

theorem residual_bound (w : AbsoluteValue E ℝ) (q : X → I → ℕ) :
    (residual E q).Bounded w 1 :=
  (Move.bounded_identity (w:=w) _ (fun _ _ => False)).rename (Scene.names_self _)
    (Scene.names_comm _ _) (fun _ _ => False.elim)

theorem Bounded.append {F : Process (blank E X) B q r} (h : F.Bounded w d)
    (A : Scene E X ι) : (Process.append A F).Bounded w d := by
  have ha : (idle A).Bounded w 1 := Move.bounded_identity _ _
  have he : Controls w (((idle A).pair F).move.L) (max 1 d) := ha.pair h
  rw [max_eq_right (Controls.one h)] at he
  exact he.rename _ _

theorem Bounded.finish {dir : Bool} {Q : Move A (B.pair C) (side dir)}
    {G : Process C (blank E X) q r} (h : Q.Bounded w d) (hu : Q.UnitVolume)
    (g : G.Bounded w b) : (Process.finish Q G hu).Bounded w (d*b) := by
  have h₀ := h.pair (Move.bounded_identity (w:=w) (packets E q) fun _ _ => False)
  rw [max_eq_left (Controls.one h)] at h₀
  have h₁ : (separate Q q).Bounded w d := h₀.rename _ _ _
  have g₀ : G.dispose.Bounded w b := by
    have he : Controls w G.move.L b := g
    exact he.rename (Equiv.refl _) (Equiv.emptySum Empty J).symm
  have g₁ := (Move.bounded_identity (w:=w) B fun _ _ => False).pair g₀
  rw [max_eq_right (Controls.one g)] at g₁
  have g₂ : (G.bank B dir).Bounded w b := g₁.weaken _
  exact Controls.mul h₁ g₂

theorem Bounded.around {dir : Bool} {F : Process (blank E X) B q r}
    {Q : Move (A.pair B) (C.pair D) (side dir)} {G : Process D (blank E X) s t}
    {a : ℝ} (hf : F.Bounded w a) (h : Q.Bounded w d) (hu : Q.UnitVolume)
    (hg : G.Bounded w b) : (F.around Q hu G).Bounded w (a*(d*b)) :=
  (hf.append A).serial (Bounded.finish h hu hg)

end Process

namespace Comparator
variable (w : AbsoluteValue E ℝ) (q f : X → ι → ℕ)

theorem move_bound : (move E q f).Bounded w 2 := by
  have h := (Controls.identity w ι).neg.upper
  rw [one_add_one_eq_two] at h
  exact h

theorem keep_bound : (keep E q f).Bounded w 2 := move_bound w q f

theorem pass_bound {G : Process (packets E (large q f)) (blank E X) s t}
    (g : G.Bounded w d) : (pass q f G).Bounded w (2*d) := by
  have h : Controls w (Process.finish (move E q f) G (unit_move E q f)).move.L (2*d) :=
    Process.Bounded.finish (move_bound w q f) _ g
  exact h.rename (Equiv.sumAssoc ι ι K).symm (Equiv.refl _)

#print axioms pass_bound
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
