import OrdersTreeRange

/-!
# Matching the two lists of root requests

The first secant needs only raw-to-field transmission. At the other
end a uniformly raised drive pays for the field computation, and
its result supplies all the raw requests.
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

namespace Raw
variable {P} (r : Raw P X) (R : Tether P A) (p : Range P c t h)
variable [∀ v, Finite (r.D v)]


def Attached (r : Raw P X) [∀ v, Finite (r.D v)]
    (R : Tether P A) (p : Range P c t h) : Prop :=
  ∀ (W : World L) (w : Signal W (X × P.Inputs)) (z : ℝ), 2*c ≤ z → z ≤ 2*(2*c) →
    W.Sees (R.includeBoth (P.tune c z z)) w → ∀ v,
      (P.walk v).Attests (r.p v) p.B (H+c)
        (fun i y => (w i y).2 v) (fun i y => r.out v (w i y).1)

theorem mono {U T : Reading L P.env} (h : U ≤ T) : R.includeBoth U ≤ R.includeBoth T := by
  apply Read.le_iff.mpr
  intro W w hw
  rw [Tether.includeBoth,World.sees_sup,World.sees_prod] at hw ⊢
  exact ⟨⟨hw.1.1,hw.1.2.mono h⟩,hw.2⟩

theorem first (att : r.Attached R p) :
    R.includeBoth (P.play c (2*c) (2*c) t) ≤ r.joint R c (2*c) t := by
  have he : 2*c ≤ 2*(2*c) := by linarith [p.C]
  apply Read.le_iff.mpr
  intro W w hw
  obtain ⟨hw,hu⟩ := World.sees_sup.mp hw
  have ha := att W w (2*c) le_rfl he hw
  rw [Tether.includeBoth,World.sees_sup,World.sees_prod] at hw ⊢
  refine ⟨⟨hw.1.1,World.sees_pi.mpr fun v => ?_⟩,hw.2⟩
  have hv := World.sees_pi.mp hw.1.2 v
  have hs := (World.sees_left.mp hu).2
  have hy := (World.sees_finset_sup.mp hs).2 v (Finset.mem_univ _)
  rw [Batch.play,World.sees_sup,Batch.chords_iff hv.assigns]
  refine ⟨hv, fun j => ?_⟩
  have diff := p.discrepancy v (ha v) le_rfl he hv j
  have h₀ := (Batch.chords_iff hy.assigns _).mp hy j
  have h₁ := h₀.sub diff
  simp only [sub_sub_cancel] at h₁
  exact h₁.of_factors (Eventually.of_forall fun _ _ _ hh => (r.p v).inj hh)

theorem last (att : r.Attached R p) :
    r.joint R c (2*(2*c)) t ≤ R.includeBoth (P.tune c (2*(2*c)+h) (2*(2*c))) := by
  have he : 2*c ≤ 2*(2*c) := by linarith [p.C]
  have hle : P.tune c (2*(2*c)) (2*(2*c)) ≤ P.tune c (2*(2*c)+h) (2*(2*c)) := by
    apply Read.le_iff.mpr
    intro W w hw
    rw [tune,World.sees_pi]
    exact fun v => (World.sees_pi.mp hw v).mono
      ((P.walk v).tune_mono (le_add_of_nonneg_right p.nonneg))
  have hseen := mono R hle
  refine sup_le hseen (Read.le_iff.mpr fun W w hw => ?_)
  have old := hw.mono hseen
  have ha := att W w _ he le_rfl old
  rw [Tether.includeBoth,World.sees_sup,World.sees_prod] at hw old
  have ass := (World.assigns_prod.mp hw.2.assigns).1
  rw [World.sees_left,ask,World.sees_finset_sup]
  refine ⟨hw.2.assigns,ass,fun v _ => ?_⟩
  rw [Batch.chords_iff ass]
  intro j
  have hv := World.sees_pi.mp hw.1.2 v
  have hl := World.sees_pi.mp old.1.2 v
  have diff := p.discrepancy v (ha v) he le_rfl hl j
  have top := (p.right v hv j).map (fun _ => (r.p v).embed)
  have hx := diff.add top
  rw [sub_add_cancel] at hx
  exact hx

#print axioms first
#print axioms last
end Raw
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
