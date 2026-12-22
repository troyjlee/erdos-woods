import OrdersAction
import OrdersRelease

/-!
# Ambient and row probes of a prism chart

The kernel of restricting one coordinate by a marker is the first jet
along that coordinate. A change of integral coordinates with an integral
inverse leaves every comparison modulo a previous kernel unchanged.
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

variable {r : Type} [Fintype r]

def ambient (r : Type) [Fintype r] (g : Strip b) :
    BProbe L I (fun i => r → T.X i) := bundle (fun _ => T.F I g)

def read (s : Jets.Slot p K) (j : ℕ) (v : r → P.R) (g : Strip b) :
    BProbe L I (fun i => r → T.X i) := (T.jet I s j g).pull (row T.C v)

theorem read_mono (s : Jets.Slot p K) (j : ℕ) (v : r → P.R) :
    Monotone (read T I s j v) := fun _ _ h => pull_mono _ (T.jet_mono I s j h)

theorem read_le (s : Jets.Slot p K) (j : ℕ) (v : r → P.R) (g : Strip b) :
    read T I s j v g ≤ ambient T I r g :=
  (pull_mono _ (T.jet_le I s j g)).trans (stable_row T.C (T.stable_F I g) v)

theorem ambient_mono (r : Type) [Fintype r] : Monotone (ambient T I r) :=
  fun _ _ h => bundle_mono fun _ => T.F_mono I h

theorem ambient_pull (M : Matrix r r P.R) (g : Strip b) :
    (ambient T I r g).pull (act T.C M) ≤ ambient T I r g :=
  stable_matrix T.C (T.stable_F I g) M

variable [DecidableEq r]

/-- A single marker on coordinate a. -/
def scaleAt (s : Jets.Slot p K) (a : r) : Matrix r r P.R :=
  Matrix.diagonal fun k => if k = a then P.eta s else 1

theorem one_kernel (hs : s.1 ≤ b.shifts) (a : r) (g : Strip b) :
    ker (act T.C (scaleAt (P := P) s a)) (ambient T I r g) =
      (T.jet I s 1 g).pull (coordinate T.X a) := by
  let v : r → P.R := fun k => if k = a then P.eta s else 1
  have hk : ker (act T.C (Matrix.diagonal v)) (ambient T I r g) =
      ker (diag fun k => T.C.act (v k)) (ambient T I r g) := by
    apply le_antisymm
    · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
      rw [← act_diag T.C, ker_pull]
    · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
      rw [act_diag T.C, ker_pull]
  unfold scaleAt
  rw [hk, ambient, ker_diag]
  have he (k : r) : ker (T.C.act (v k)) (T.F I g) = T.C.ker (v k) (T.F I g) := rfl
  simp_rw [he]
  apply le_antisymm
  · apply bundle_le_iff.mpr
    intro k
    by_cases h : k = a
    · subst k
      simp [v, ← T.one_eq_ker I hs]
    · have hz : T.C.ker 1 (T.F I g) = ⊥ := by
        simpa only [Coeff.star_one] using T.C.kill_ker 1 (T.F I g)
      simp [v, h, hz]
  · have ha := member (fun k => T.C.ker (v k) (T.F I g)) a
    exact le_trans (by simp [v, ← T.one_eq_ker I hs]) ha

theorem compose_unit {A B : Matrix r r P.R} (h : A*B = 1)
    (M : Matrix r r P.R) (R : BProbe L I (fun i => r → T.X i)) :
    ker (act T.C (M*A)) R = ker (act T.C M) R := by
  apply le_antisymm
  · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
    let Q := ker (act T.C (M*A)) R
    have he := act_mul T.C Q (M*A) B
    rw [Matrix.mul_assoc, h, Matrix.mul_one] at he
    rw [← he, show Q.pull (act T.C (M*A)) = ⊥ from ker_pull _ _, pull_bot]
  · refine le_ker.mpr ⟨ker_le _ _, ?_⟩
    rw [← act_mul T.C, ker_pull, pull_bot]

#print axioms one_kernel
#print axioms compose_unit
end ErdosWoods.Comparison.Orders.Jet
