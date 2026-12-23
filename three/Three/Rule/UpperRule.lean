import Three.Rule.Valid

/-! # Applying the upper test to the three terms of (8) -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open Blocks (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


abbrev Family (p : ℕ) [Fact p.Prime] (L : ℝ) (a : Data N) (q : ℕ) (t : ℤ) (len : Measure) :=
  w877795 p depth L e scale (sites a q t) len

def goal (p : ℕ) [Fact p.Prime] (a : Data N) (q : ℕ) (t : ℤ) :=
  lift p (Closed p) (special a q t)

def sampled (p : ℕ) [Fact p.Prime] (a : Data N) :=
  nodes p (Closed p) (graph (weight a.row))

def filters (p : ℕ) [Fact p.Prime] (a : Data N) := tests (sampled p a)

theorem origin_point :
    w664217 p (Closed p) (0 : Axis → ℤ) = (0 : Point p (Closed p)) := by
  funext i
  simp [w664217]

variable {a : Data N} {len : Measure}

theorem upper_each (data : Family p L a q t len) (hl : 0 < L)
    (h : UpperTest p L (25*e) (filters p a).deg (filters p a).grid (atPoint (goal p a q t))) :
    len source each ≤ allowance := by
  rw [← allowance_eq]
  apply data.upper .goal (.node first) others Finset.univ Finset.univ (3*e) (30*e)
    ⟨.s,Finset.mem_univ _⟩ (Finset.Subset.refl _)
  intro F hf ho
  change ev (Closed p) depth (goal p a q t) F = 0
  refine (ev_eq (goal p a q t) F).trans ?_
  apply h F
  · have he := e_pos
    exact (Bridge.ordinary (by positivity)).mpr hf
  have he := e_pos
  apply (grid_vanish (sampled p a) (by positivity)).mpr
  intro j
  have hj := ho (.node j) ((mem_nodes _).mpr ⟨j,rfl⟩)
  rw [show 30*e-3*e-2*e = 25*e by ring] at hj
  exact hj

theorem upper_orig (data : Family p L a q t len) (hl : 0 < L)
    (h : UpperTest p L e (filters p a).deg (filters p a).origin (atPoint (goal p a q t))) :
    len source origin ≤ allowance := by
  rw [← allowance_eq]
  apply data.upper .goal .orig [] originSet Finset.univ (3*e) (6*e)
    ⟨.r,by decide⟩ (Finset.subset_univ _)
  intro F hf ho
  have he := e_pos
  change ev (Closed p) depth (goal p a q t) F = 0
  refine (ev_eq (goal p a q t) F).trans ?_
  apply h F ((Bridge.ordinary (by positivity)).mpr hf)
  apply (vanish (0:Point p (Closed p)) originSet (by positivity)).mpr
  have h₀ := ho .orig (by simp)
  rw [sites,origin_point,show 6*e-3*e-2*e = e by ring] at h₀
  exact h₀

theorem upper_goal (data : Family p L a q t len) (hl : 0 < L)
    (h : UpperTest p L e (filters p a).deg (translated flagSet (goal p a q t))
      (atPoint (goal p a q t))) :
    len source atGoal ≤ allowance := by
  rw [← allowance_eq]
  apply data.upper .goal .goal [] flagSet Finset.univ (3*e) (6*e)
    ⟨.W,by decide⟩ (Finset.subset_univ _)
  intro F hf ho
  have he := e_pos
  change ev (Closed p) depth (goal p a q t) F = 0
  refine (ev_eq (goal p a q t) F).trans ?_
  apply h F ((Bridge.ordinary (by positivity)).mpr hf)
  apply (vanish (goal p a q t) flagSet (by positivity)).mpr
  have h₀ := ho .goal (by simp)
  rw [show 6*e-3*e-2*e = e by ring] at h₀
  exact h₀

#print axioms upper_each
#print axioms upper_orig
#print axioms upper_goal
end ErdosWoods.Three.Rule
