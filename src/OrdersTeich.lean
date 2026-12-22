import OrdersLiteral

/-!
# Calibration at a specified energy

On a common simple strip, the kernel of each Teichmüller multiplier is
exactly the part of the full coordinate probe below its valuation. Thus
the extra cost of any joint reading over these coordinate probes is just
the unrestricted capacity of its transform by the diagonal multiplier.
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
open Transport
open scoped Matrix
variable {r : Type} [Fintype r] [DecidableEq r] {D : Band} {w : ℝ}

def reserve (g : Strip b) (w : ℝ) : Strip b :=
  g.lower (fun r => g r - g.tilt w r) (g.measurable.sub (g.tilt w).measurable)
    (fun r _ => ⟨sub_nonneg.mpr (g.tilt_le w r), sub_le_self _ ((g.tilt w).nonneg _)⟩)
    (fun _ hr => by rw [g.off hr, (g.tilt w).off hr, sub_zero])

theorem reserve_le (g : Strip b) (w : ℝ) : reserve g w ≤ g :=
  fun r => sub_le_self _ ((g.tilt w).nonneg r)

theorem reserve_low (g : Strip b) (hw : 0 ≤ w) : (reserve g w).Low w := by
  intro r hr
  change r * (g r - g.tilt w r) ≤ w
  rw [mul_sub, Strip.tilt_energy _ hw hr]
  exact sub_le_comm.mpr (le_max_right ..)

theorem reserve_area (g : Strip b) (w : ℝ) :
    (reserve g w).area = g.area - (g.tilt w).area := by
  unfold Strip.area
  rw [← MeasureTheory.integral_sub g.integral (g.tilt w).integral]
  rfl

theorem teich_ker {z : P.R} (s : Jets.Slot p K) (ht : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    ker (T.C.act z) (T.F I g) = T.F I (reserve g (P.w s z)) := by
  symm
  apply eq_of_cap_le
  · refine le_ker.mpr ⟨T.F_mono I (reserve_le g _), ?_⟩
    change T.C.star z _ = _
    rw [T.star_F I s ht hn, Strip.tilt_eq_bot (reserve_low g (P.w_nonneg _ _)), Frame.F_bot]
  · rw [cap_ker]
    change (T.F I g).cap - (T.C.star z (T.F I g)).cap ≤ _
    rw [T.star_F I s ht hn, Frame.cap_F, Frame.cap_F, Frame.cap_F, reserve_area]
    exact le_of_eq (by ring)

theorem energy_kernel (s : Jets.Slot p K) (z : r → P.R) (ht : ∀ a, P.isTeich (z a))
    (hn : ∀ a, z a ≠ 0) (g : Strip b) :
    ker (act T.C (Matrix.diagonal z)) (ambient T I r g) =
      bundle (fun a => T.F I (reserve g (P.w s (z a)))) := by
  have he : ker (act T.C (Matrix.diagonal z)) (ambient T I r g) =
      ker (diag fun a => T.C.act (z a)) (ambient T I r g) := by
    apply le_antisymm
    · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
      rw [← act_diag T.C, ker_pull]
    · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
      rw [act_diag T.C, ker_pull]
  rw [he,ambient, ker_diag]
  exact congrArg bundle (funext fun a => teich_ker T I s (ht a) (hn a) g)

end ErdosWoods.Comparison.Orders.Jet



namespace ErdosWoods.Comparison.Orders.Transport
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {A B R : BProbe L I X} {f : ∀ i, Y i →+ X i}

/-- Exact defect over the kernel on the ambient master. -/
theorem over_kernel (hA : A ≤ R) (f : ∀ i, Y i →+ X i) :
    A.defect (ker f R) = (A.pull f).cap := by
  have he := congrArg cap (ker_eq (show ker f R ≤ A ⊔ ker f R from le_sup_right)
    (sup_le hA (ker_le f R)))
  rw [cap_ker, pull_sup, ker_pull, sup_bot_eq] at he
  rw [defect]
  linarith only [he]

#print axioms over_kernel
end ErdosWoods.Comparison.Orders.Transport
