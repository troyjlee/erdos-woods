import Three.Bridge.Regular
import Three.Bridge.ShortValues
import Three.Bridge.Interpolate
import Three.Bridge.Lift

/-!
# Interpolation with a single reciprocal parameter

After the other five parameters have been interpolated, each remaining
sample permits the adjustment fixing the long coordinates. At most one
of these samples is singular. Interpolate along the resulting Laurent
curve and specialize to the given integral target.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Three.Bridge
open Threshold Ambient Fibre
open ErdosWoods.Three.Grouped (Slot Row weight)
open ErdosWoods.Three.Witt
open WittVector (truncate)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {w : Slot → ℕ} {v u : Fin 6 → ZMod (p^2)}

def reps (v : Fin 6 → ZMod (p^2)) : Params := fun i => (v i).val

private theorem reps_graph (w : Slot → ℕ) (v : Fin 6 → ZMod (p^2)) (i : Axis) :
    (identify (graph w) (reps v) i : ZMod (p^2)) = site w v i := by
  have h : Int.castRingHom (ZMod (p^2)) ∘ reps v = v := by
    ext j
    simp [reps]
  rw [identify_graph]
  change Int.castRingHom (ZMod (p^2)) _ = _
  rw [site_map,h]

private theorem truncate_graph (g : Axis → ℤ)
    (hg : ∀ i, (g i : ZMod (p^2)) = site w u i)
    (h : Fixed w u v) (i : Axis) (hi : depth i ≠ 1) :
    truncate (depth i) (lift p K g i) =
      truncate (depth i) (lift p K (identify (graph w) (reps v)) i) := by
  apply w403962.w053878
  apply Int.modEq_iff_dvd.mpr
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mp ((hg i).trans
    ((h.long i hi).trans (reps_graph w v i).symm))
  rw [Nat.cast_pow] at he
  exact (pow_dvd_pow (p:ℤ) (depth_le i)).trans he.dvd

private theorem red_lift (K : Type) [Field K] [CharP K p] (f : Axis → ℤ)
    (hf : ∀ i, (f i : ZMod (p^2)) = site w u i) (i : Axis) :
    red K (site w u i) = lo (lift p K f i) := by
  rw [← hf,lift,map_intCast,map_intCast]

omit [Fact p.Prime] in
private theorem within (hp : slices+1 < p) {v : Fin 6 → ZMod (p^2)}
    (h : ∃ n : ℕ, n ≤ slices+1 ∧ v 3 = n) :
    0 ≤ reps v 3 ∧ reps v 3 ≤ (slices+1 : ℕ) := by
  obtain ⟨n,hn,e⟩ := h
  have h' : n < p^2 :=
    (hn.trans_lt hp).trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [reps,e,ZMod.val_natCast_of_lt h']
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast hn⟩

theorem reciprocal [IsAlgClosed K] (k : Row) (hp : G₀ < p)
    {L : ℝ} (hl : 0 < L) (f : Axis → ℤ)
    (hs : IsUnit (S₀ u)) (hψ : IsUnit (base u 2))
    (hf : ∀ i, (f i : ZMod (p^2)) = site (weight k) u i) :
    UpperTest p L (11*e) (tests (nodes p K (graph (weight k)))).deg
      (tests (nodes p K (graph (weight k)))).grid (atPoint (lift p K f)) := by
  intro A deg ord
  have hp' := (by decide +kernel : slices+1 ≤ G₀).trans_lt hp
  obtain ⟨b,hb,hv,hx,hj⟩ := samples K hp' (weight k) hs
  have ep := e_pos
  have h2 := (Grouped.ranges k).2.1.1
  refine Curve.interpolate (L:=(1+3*e)*L) (θ:=11*e*L/10)
    (lift p K f) (values (red K) (weight k) u) (by positivity) (by positivity) ?_
    deg (fun i _ => degree_values _ _ _ _) _ hx hj
    (fun j => lift p K (identify (graph (weight k)) (reps (b j))))
    (fun j => truncate_graph f hf (hb j)) ?_ ?_ ((hψ.map (red K)).ne_zero) ?_
  · norm_num [slices,e]
    linarith only [hl]
  · intro j i hi
    rw [← red_lift K _ (reps_graph (weight k) (b j))]
    exact (hb j).eval_values _ h2 hs i hi
  · exact fun j => propagate _ (graph_slices k) hp hl deg ord _ (within hp' (hv j))
  intro i hi
  rw [← red_lift K _ hf]
  exact (Fixed.refl _ _).eval_values _ h2 hs i hi

#print axioms reciprocal
end ErdosWoods.Three.Bridge
