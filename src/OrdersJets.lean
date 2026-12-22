import OAI.NumberTheory.Beal.JetBounds.Jet

/-!
# Variable-order jet measurements in the OAI pricing system

The original cap and cancellation statements are exposed at orders
one and two. Here the order is only restricted by the current
precision budget, which can be chosen after the orders.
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

theorem lower (s : Jets.Slot p K) (hj : j < b.n) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s (j+1) g) = T.jet I s j g := by
  have hb : T.C.star (P.xi s.1) (T.block I s.1 (j+1) g) = T.block I s.1 j g := by
    rw [Frame.block, ← Coeff.star_mul, ← pow_succ,
      show b.n-(j+1)+1 = b.n-j by omega, Frame.block]
  rw [Frame.jet, ← Coeff.star_mul, pow_succ, mul_assoc, P.coeta_mul,
    mul_comm, Coeff.star_mul, hb, Frame.jet]

theorem kernel (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [Frame.jet, Frame.block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor hj (by rw [← mul_pow, P.coeta_mul])).symm

theorem kill (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [kernel T I hs hj, Coeff.kill_ker]

theorem congr (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {a c : P.R} (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (kill T I hs hj g) hd)

theorem depth_mono (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {k : ℕ} (hk : k ≤ j) (g : Strip b) : T.jet I s k g ≤ T.jet I s j g := by
  rw [kernel T I hs hj, kernel T I hs (by omega : 2*k ≤ b.n)]
  exact T.C.ker_dvd (pow_dvd_pow _ hk) _

theorem cap (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  induction j with
  | zero => simp [T.jet_zero I hs]
  | succ j ih =>
    have he : T.C.ker (P.eta s) (T.F I g) ≤ T.jet I s (j+1) g := by
      rw [← T.one_eq_ker I hs]
      exact depth_mono T I hs hj (by omega) g
    rw [← T.C.cap_add (P.eta s), T.C.ker_interval he (T.jet_le I s (j+1) g),
      ← T.one_eq_ker I hs, lower T I s (by omega : j < b.n), T.cap_one I hs, ih (by omega)]
    push_cast
    ring

theorem scaled (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  induction j with
  | zero => simp [T.jet_zero I hs]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← T.C.cap_add (P.eta s),
      Coeff.star_swap, lower T I s (by omega : j < b.n)]
    refine add_le_add (ih (by omega)) ?_
    rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
    apply cap_mono
    refine T.C.le_ker.mpr ⟨T.C.star_mono _ (depth_mono T I hs hj (by omega) g), ?_⟩
    rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem unit (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (scaled T I hs hj hn g)
  simp [cap T I hs hj, Prism.w, ha]

#print axioms cap
#print axioms scaled
end ErdosWoods.Comparison.Orders.Jet
