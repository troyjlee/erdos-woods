import OrdersAligned

/-!
# The part released by a pivot

A row at order j+1 has precisely one more order than its predecessor.
If the new direction has valuation w, it cuts down only the heights
above w. The heights below w already disappear in the old kernel.
This statement is uniform in the order, including j = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}

variable {D : Band} {w v : ℝ}

theorem tilt_add (g : Strip b) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (g.tilt v).tilt w = g.tilt (v+w) := by
  refine Strip.ext_pos fun r hr => ?_
  rw [Strip.tilt_apply _ hw hr, Strip.tilt_apply _ hv hr,
    Strip.tilt_apply _ (add_nonneg hv hw) hr, add_div]
  have := div_nonneg hw hr.le
  grind

/-- A bottom slice of constant energy on D. -/
theorem floor_slice (h : g.High D w) (hw : 0 ≤ w) :
    ∃ f : Strip b, f ≤ g ∧ f.Low w ∧ f.area = w * D.width := by
  let f : Strip b := g.lower (fun r => g r - g.tilt w r)
    (g.measurable.sub (g.tilt w).measurable)
    (fun r _ => ⟨sub_nonneg.mpr (g.tilt_le w r), sub_le_self _ ((g.tilt w).nonneg _)⟩)
    (fun _ hr => by rw [g.off hr, (g.tilt w).off hr, sub_zero])
  have hle : f ≤ g := fun r => sub_le_self _ ((g.tilt w).nonneg r)
  have hf : f.Low w := by
    intro r hr
    change r * (g r - g.tilt w r) ≤ w
    rw [mul_sub, Strip.tilt_energy _ hw hr]
    exact sub_le_comm.mpr (le_max_right ..)
  have high : f.High D w := by
    refine ⟨h.1.of_le hle, fun r hr => ?_⟩
    change w ≤ r * (g r - g.tilt w r)
    rw [mul_sub, Strip.tilt_energy _ hw (D.mem_pos hr),
      max_eq_right (sub_nonneg.mpr (h.2 r hr)), sub_sub_cancel]
  refine ⟨f, hle, hf, ?_⟩
  simpa only [Strip.tilt_eq_bot hf, Strip.area_bot, sub_zero] using
    Strip.area_sub_tilt_eq high hw

theorem reduce_top (s : Jets.Slot p K) (hj : j < b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s (j+1) g) = T.jet I s 1 g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Coeff.star_mul, lower T I s hj, ih (by omega)]

/-- Charge for the remaining part of a row, after the lower orders and
the short bottom slice of this order have both been supplied. -/
theorem release (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n) {f : Strip b} (h : f ≤ g) :
    (T.jet I s (j+1) g).defect (T.jet I s j g ⊔ T.jet I s (j+1) f) =
      g.area - f.area := by
  have hl : (T.jet I s j g ⊔ T.jet I s (j+1) f) ≤ T.jet I s (j+1) g :=
    sup_le (depth_mono T I hs hj (by omega) g) (T.jet_mono I s _ h)
  have hk : T.C.ker (P.eta s ^ j) (T.F I g) ≤ T.jet I s j g ⊔ T.jet I s (j+1) f :=
    (kernel T I hs (by omega : 2*j ≤ b.n) g).symm.le.trans le_sup_left
  rw [defect_of_ge hl, cap T I hs hj, ← T.C.cap_add (P.eta s ^ j),
    T.C.ker_interval hk (hl.trans (T.jet_le I _ _ g)), ← kernel T I hs (by omega : 2*j ≤ b.n),
    cap T I hs (by omega : 2*j ≤ b.n), Coeff.star_sup, kill T I hs (by omega : 2*j ≤ b.n),
    bot_sup_eq, reduce_top T I s (by omega), T.cap_one I hs]
  push_cast
  ring

#print axioms floor_slice
#print axioms release
end ErdosWoods.Comparison.Orders.Jet
