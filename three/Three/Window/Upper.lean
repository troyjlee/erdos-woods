import Three.Window.Projections
import Three.Window.Rule
import Three.Rule.Length
import Three.Volume.Coordinates

/-!
# Applying the refined tests

After a change of length by a factor 100004/100000, the existing
reciprocal interpolation theorem suffices. The full grid test uses no
gap and the one-axis flag pays for the other fifteen coordinates.
The lower test uses the complementary fraction of the width.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Simultaneous Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)
open Rule (Label Expr Atom Measure first others mem_nodes sites filters goal sampled allowance_eq
  scale_big count_list others_length Valid)
open Threshold (Below Above allowance)

open Rule (Cut piece join_list zero_part)
variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}
variable {a : Data N} {len : Measure} {F : Cut p L}

abbrev Family (p : ℕ) [Fact p.Prime] (L : ℝ) (a : Data N) (q : ℕ) (t : ℤ) (len : Measure) :=
  Volume.Tuned p depth L e scale (sites a q t) len (17/16) cuts

theorem upper_each (data : Family p L a q t len) (hl : 0 < L)
    (h : Threshold.UpperTest p (100004/100000*L) (11*Threshold.e)
      (filters p a).deg (filters p a).grid (atPoint (goal p a q t))) :
    len source each ≤ allowance := by
  rw [← allowance_eq]
  apply data.upper .goal (.node first) others Finset.univ Finset.univ (10626/10000*e) (195979/100000*e)
    ⟨.s,Finset.mem_univ _⟩ (Finset.Subset.refl _)
  intro F hf ho
  change ev (Closed p) depth (goal p a q t) F = 0
  refine (ev_eq (goal p a q t) F).trans (h F ?_ ?_)
  · have he := e_pos
    obtain ⟨n,u,lt⟩ := (Bridge.ordinary (by positivity)).mpr hf
    refine ⟨n,u,lt.trans_le ?_⟩
    unfold Threshold.e e
    linarith only [mul_nonneg hl.le (Nat.cast_nonneg (α:=ℝ) p)]
  have he := Threshold.e_pos
  apply (grid_vanish (sampled p a) (by positivity)).mpr
  intro j
  have hj := ho (.node j) ((mem_nodes _).mpr ⟨j,rfl⟩)
  rw [show 195979/100000*e-10626/10000*e-Volume.fee depth e (Finset.univ : Finset Axis) Finset.univ =
      89719/100000*e by simp [Volume.fee];ring] at hj
  apply w230301.mpr
  intro u hu
  apply lt_of_le_of_lt _ (w230301.mp hj u hu)
  unfold Threshold.e e
  linarith only [hl]

theorem flag_share :
    16 * (w779380.v834982 depth flagSet).card = Fintype.card (v973332 depth) := by
  have eq : (w779380.v834982 depth flagSet).card = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨⟨(.W,0),by decide⟩,Finset.ext fun β => ?_⟩
    rw [w779380.v834982,Finset.mem_filter,flagSet,Finset.mem_singleton]
    refine ⟨fun h => Finset.mem_singleton.mpr ?_,fun h => ?_⟩
    · obtain ⟨⟨i,j⟩,hj⟩ := β
      have hi : i = .W := h.2
      subst i
      have hj' : j < 1 := hj
      exact Subtype.ext (Prod.ext rfl (show j = 0 by omega))
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨Finset.mem_univ _,rfl⟩
  rw [eq]
  exact (show (16:ℕ) * 1 = 16 by decide).trans Volume.coordinate_count.symm

theorem upper_goal (data : Family p L a q t len) :
    len source atGoal ≤ allowance := by
  rw [← allowance_eq]
  apply data.upper .goal .goal [] flagSet Finset.univ (10626/10000*e) (20002/10000*e)
    ⟨.W,by decide⟩ (Finset.subset_univ _)
  intro F _ ho
  have h₀ := ho .goal (by simp)
  have ne : flagSet ≠ (Finset.univ : Finset Axis) := by
    intro h
    have a : Axis.s ∈ flagSet := h.symm ▸ Finset.mem_univ _
    exact (by decide : Axis.s ∉ flagSet) a
  rw [show 20002/10000*e-10626/10000*e-Volume.fee depth e flagSet Finset.univ = 0 by
    simp only [Volume.fee,ne,flag_share,↓reduceIte];ring] at h₀
  change ev (Closed p) depth (goal p a q t) F = 0
  refine (ev_eq (goal p a q t) F).trans (at_target (T:=flagSet) ?_)
  obtain ⟨n,m,h⟩ := (vanish (P:=F) (goal p a q t) flagSet (L:=0*L) (by simp)).mpr h₀
  rw [zero_mul,zero_mul] at h
  exact (translated flagSet (goal p a q t)).mono m (by exact_mod_cast (h : 0 < (n:ℝ)))

end ErdosWoods.Three.Window
