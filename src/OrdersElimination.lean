import OrdersAmbient

/-!
# Elimination of one row order on an actual pricing-system probe

A chart resolves a probe at cost d if it kills its requested tests and
captures the full kernel with an energy margin of d. Adding one admissible
row order preserves this invariant and measures the new capacity exactly.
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

variable {r : Type} [Fintype r] [DecidableEq r]
variable {M : Matrix r r P.R} {v : r → P.R} {a : r} {z : P.R}
variable {D : Band} {d : ℝ} {Q : BProbe L I (fun i => r → T.X i)}

def Resolves (g : Strip b) (Q : BProbe L I (fun i => r → T.X i))
    (M : Matrix r r P.R) (d : ℝ) : Prop :=
  Q.pull (act T.C M) = ⊥ ∧
  ker (act T.C M) (ambient T I r (g.tilt d)) ≤ Q

theorem start (g : Strip b) : Resolves T I g ⊥ (1 : Matrix r r P.R) 0 := by
  constructor
  · exact pull_bot _
  · have he := ker_pull (act T.C (1 : Matrix r r P.R)) (ambient T I r (g.tilt 0))
    rw [act_one T.C] at he
    exact he.le

theorem change {A B : Matrix r r P.R} (h : A*B = 1) (hQ : Resolves T I g Q M d) :
    Resolves T I g Q (M*A) d := by
  constructor
  · rw [← act_mul T.C, hQ.1, pull_bot]
  · rw [compose_unit T I h]
    exact hQ.2

/-- The row has a unique leading coefficient after the current chart. -/
structure Leading (s : Jets.Slot p K) (j : ℕ) (v : r → P.R) (M : Matrix r r P.R)
    (a : r) (z : P.R) : Prop where
  diag : (v ᵥ* M) a = P.eta s ^ j * z
  nz : P.ev s z ≠ 0
  off (k : r) : k ≠ a → P.eta s ^ (j+1) ∣ (v ᵥ* M) k

theorem leading (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (h : Leading (P := P) s j v M a z) (f : Strip b) :
    (read T I s (j+1) v f).pull (act T.C M) =
      (T.jet I s 1 (f.tilt (P.w s z))).pull (coordinate T.X a) := by
  rw [read, row_comp T.C]
  have hc : ∀ k, T.C.star ((v ᵥ* M) k - (Pi.single a (P.eta s ^ j * z) : r → P.R) k)
      (T.jet I s (j+1) f) = ⊥ := by
    intro k
    apply T.C.kill_dvd (kill T I hs hj f)
    by_cases he : k = a
    · subst k
      simp [h.diag]
    · simpa only [Pi.single_eq_of_ne he, sub_zero] using h.off k he
  rw [congr_row T.C _ _ _ hc, single_row T.C, Coeff.star_mul, reduce_top T I s (by omega),
    T.one_scalar I hs h.nz]

/-- Advancing to the next order preserves both sides of the kernel invariant. -/
theorem advance (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (h : Leading (P := P) s j v M a z) (hQ : Resolves T I g Q M d) (hd : 0 ≤ d) :
    Resolves T I g (read T I s (j+1) v g ⊔ Q) (M * scaleAt (P := P) s a) (d + P.w s z) := by
  let A := act T.C M
  let B := act T.C (scaleAt (P := P) s a)
  have hm (U : BProbe L I (fun i => r → T.X i)) :
      U.pull (act T.C (M * scaleAt (P := P) s a)) =
        U.pull (fun i => (A i).comp (B i)) :=
    (act_mul T.C U M _).symm.trans (pull_pull _ _ _)
  constructor
  · rw [← act_mul T.C, pull_sup, hQ.1, sup_bot_eq, leading T I hs hj h,
      ← one_kernel T I hs, ker_pull]
  · let f := g.tilt d
    let e := f.tilt (P.w s z)
    let Y := ker (act T.C (M * scaleAt (P := P) s a)) (ambient T I r e)
    rw [← tilt_add g hd (P.w_nonneg _ _)]
    have he : Y ≤ ker (fun i => (A i).comp (B i)) (ambient T I r e) :=
      le_ker.mpr ⟨ker_le _ _, by rw [← hm]; exact ker_pull _ _⟩
    refine he.trans (le_trans (step (g := B) hQ.2 (read_le T I s (j+1) v f)
      (ambient_mono T I r (f.tilt_le _)) ?_) (sup_le_sup (read_mono T I _ _ _ (g.tilt_le d)) le_rfl))
    rw [leading T I hs hj h, ← one_kernel T I hs]
    exact ker_mono _ (ambient_pull T I M e)

/-- Exact capacity difference. The lower estimate uses the measured image
of the new jet. For the reverse estimate, the small low slice is in the
kernel captured by the previous chart. -/
theorem increment (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (h : Leading (P := P) s j v M a z) (hQ : Resolves T I g Q M d) (hd : 0 ≤ d)
    (hg : g.High D (d + P.w s z)) (hold : read T I s j v g ≤ Q) :
    (read T I s (j+1) v g ⊔ Q).cap = Q.cap + g.area - D.width * P.w s z := by
  have hw := P.w_nonneg s z
  suffices he : (read T I s (j+1) v g).defect Q = g.area - D.width * P.w s z by
    rw [defect] at he
    linarith only [he]
  apply le_antisymm
  · have hh : (g.tilt d).High D (P.w s z) := Strip.High.tilt
      (by rwa [add_comm] : g.High D (P.w s z+d)) hd
    obtain ⟨f,hf,hlo,ha⟩ := floor_slice hh hw
    have hi : read T I s (j+1) v f ≤ Q := by
      refine le_trans (le_ker.mpr ⟨(read_le T I _ _ _ _).trans (ambient_mono T I r hf), ?_⟩) hQ.2
      rw [leading T I hs hj h, Strip.tilt_eq_bot hlo, Frame.jet_bot, pull_bot]
    have he : ((T.jet I s j g ⊔ T.jet I s (j+1) f).pull (row T.C v)) ≤ Q := by
      rw [pull_sup]
      exact sup_le hold hi
    refine le_trans (defect_mono le_rfl he) ?_
    unfold read
    refine le_trans (defect_pull_le _ _ _) ?_
    rw [release T I hs hj (hf.trans (g.tilt_le d)), ha, mul_comm]
  · refine le_trans ?_ (defect_pull_le (act T.C M) _ _)
    rw [hQ.1, defect_bot, leading T I hs hj h, cap_coordinate, T.cap_one I hs]
    have he := Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left hd)) hw
    rw [mul_comm]
    linarith only [he]

#print axioms advance
#print axioms increment
end ErdosWoods.Comparison.Orders.Jet
