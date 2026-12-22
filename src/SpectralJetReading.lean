import OrdersSweepTariff

/-!
# Rectangular jet readings on a typed alphabet
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep (see)
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X} {I : Sector}
  {t a d h : ℝ} {g : Band} {W : World L.series} {r : X → 𝓞 K}
  (T : Frame L.series P b) (s : Jets.Slot v.resPrime K) (j : ℕ)

def watch (T : Frame L.series P b) (I : Sector) (s : Jets.Slot v.resPrime K) (j : ℕ)
    (g : Band) (E : Env X) (h : ℝ) (r : X → 𝓞 K) : Reading L.series E :=
  (T.jet I s j (Strip.rect b g h)).raw.read (fun i x => T.global i (r x))

theorem sees_watch {x : W.Val (fun _ => X)} (hr : E.Typed I r) :
    W.Sees (watch T I s j g E h r) x ↔ W.Assigns (fun _ => E) x ∧
      W.Supplies (.full I) (T.jet I s j (Strip.rect b g h))
        (T.push W (fun i ω => r (x i ω))) := by
  rw [watch,World.sees_read (f:=fun i x => T.global i (r x)) (.of_forall fun i => hr.post (T.global i)),World.supplies_full]
  rfl

theorem from_literal (hr : E.Typed I r) (hh : 0 ≤ h) :
    watch T I s j g E h r ≤ see L.series E h r := by
  refine Read.le_iff.mpr fun W x hx => (sees_watch T s j hr).mpr ⟨hx.assigns,?_⟩
  have hc := ((Strip.le_rect (D:=g) (b:=b) hh).mp le_rfl).2
  exact Sweep.tap_jet hc (hx.assigns.typed (.of_forall fun _ => hr))
    (hx.assigns.zero.map (fun _ => r)) (World.sees_tap.mp hx).2

omit [Fintype X] [Nonempty X] in
theorem rect_chord (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : h = (1-t)*a + t*d)
    (ea : g.hi*a ≤ b.energy) (ed : g.hi*d ≤ b.energy) :
    Strip.Chord t (Strip.rect b g a) (Strip.rect b g d) (Strip.rect b g h) := by
  have hh : 0 ≤ h := he.symm ▸ add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hd)
  have eh : g.hi*h ≤ b.energy := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ed ht.1]
  refine ⟨ht,fun r hr => ?_⟩
  rw [(Strip.rect_flat ha ea).2 r hr,(Strip.rect_flat hd ed).2 r hr,
    (Strip.rect_flat hh eh).2 r hr]
  by_cases hg : r ∈ g
  · simpa only [g.up_of_mem _ _ hg,max_eq_right ha,max_eq_right hd,max_eq_right hh] using he
  simp [g.up_of_notMem _ _ hg]

#print axioms from_literal
#print axioms rect_chord

end ErdosWoods.Comparison.Orders.Tree.Polar
