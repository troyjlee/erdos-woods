import OrdersScalarPanels
import OrdersBase

/-! # The prefix gain is bounded below by the scalar kernel capacity -/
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
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
open Finset Filter OAI.NumberTheory.Transcendence.Arith

namespace Scalar
variable {q N : ℕ} [NeZero q] [NeZero N] {t : ℝ}


def hear (I : Sector) (K : Type) [Field K] [NumberField K] (q N : ℕ)
    [NeZero q] [NeZero N] (t : ℝ) : BProbe L I (fun _ => ModO K (q*N)) :=
  (BProbe.tap t).pull (down (dvd_mul_right q N))

theorem cost (ht : 0 ≤ t) :
    (hear (L:=L) I K q N t).cap = t * Real.log (Nat.card (ModO K q)) := by
  rw [hear,cap_pull _ _ (surj_down _),cap_tap ht]

theorem hear_eq (ht : 0 ≤ t) :
    hear (L:=L) I K q N t =
      ker (fun _ => inflate q N) (BProbe.tap t) := by
  apply eq_of_cap_le
  · apply le_ker.mpr
    constructor
    · exact (le_tap ht).mpr ((ceil_tap ht).pull ht _)
    · rw [hear,pull_pull]
      have he : (fun i : ι => (down (dvd_mul_right q N) i).comp
          (inflate (K:=K) q N)) = 0 := by
        refine funext fun i => AddMonoidHom.ext fun x => ?_
        obtain ⟨x,rfl⟩ := modO_surjective x
        change down (dvd_mul_right q N) i (inflate q N (modO N x)) = 0
        rw [inflate_modO,down_modO,modO_eq_zero]
        exact dvd_mul_right ..
      rw [he,pull_zero]
  · have hq := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [cap_ker,preserve_tap ht (.of_forall fun _ => inflate_inj hq N),cap_tap ht,
        cap_tap ht,cost I ht]
    have hc : Nat.card (ModO K (q*N)) = Nat.card (ModO K q) * Nat.card (ModO K N) := by
      simp [ModO.card,mul_pow]
    rw [hc,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact le_of_eq (by ring)

def fine (q : ℕ) [NeZero q] (R : BProbe L I (fun _ => ModO K N)) :=
  R.pull (down (dvd_mul_left N q))

theorem defect_le (q : ℕ) [NeZero q] (R : BProbe L I (fun _ => ModO K N))
    (ht : 0 ≤ t) (h : R.Ceil t) :
    (hear (L:=L) I K q N t).defect (fine I q R) ≤
      t * Real.log (Nat.card (ModO K q)) -
        (R.cap - (R.pull (fun _ => AddMonoidHom.mulLeft (modO N (q:𝓞 K)))).cap) := by
  have hp : ker (fun _ => inflate q N) (fine I q R) ≤ hear I K q N t ⊓ fine I q R := by
    rw [hear_eq I ht]
    exact le_inf (ker_mono _ ((le_tap ht).mpr (h.pull ht _))) (ker_le _ _)
  rw [defect_inf,cost I ht]
  refine sub_le_sub_left (le_trans (le_of_eq ?_) (cap_mono hp)) _
  rw [cap_ker,fine,cap_pull _ _ (surj_down _),pull_pull]
  have he : (fun i : ι => (down (dvd_mul_left N q) i).comp (inflate (K:=K) q N)) =
      (fun _ => AddMonoidHom.mulLeft (modO N (q:𝓞 K))) := by
    refine funext fun i => AddMonoidHom.ext fun x => ?_
    obtain ⟨x,rfl⟩ := modO_surjective x
    change down (dvd_mul_left N q) i (inflate q N (modO N x)) = modO N _ * modO N x
    rw [inflate_modO,down_modO,map_mul]
  rw [he]

#print axioms defect_le
end Scalar
end ErdosWoods.Comparison.Orders.Jet
