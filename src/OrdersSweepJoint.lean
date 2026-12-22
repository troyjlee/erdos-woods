import OrdersSweepPair

/-!
# A full shifted period with independent auxiliary residues

Use a depth proportional to area on the auxiliary alphabet. This is
affine along the same chords as the main probes.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

namespace Bands
variable (B : Bands p A)


variable (V : Type) [Finite V] [AddCommGroup V]

def average (g : Strip b) := g.area / Real.log p.val

theorem avg_nonneg (g : Strip b) : 0 ≤ average g :=
  div_nonneg (MeasureTheory.integral_nonneg g.nonneg) (log_prime_pos p).le

theorem avg_chord {f g h : Strip b} {t : ℝ} (hc : Strip.Chord t f g h) :
    average h = (1-t)*average f + t*average g := by
  rw [average,average,average,hc.area]
  ring

theorem avg_flat {D : Band} (hd : Period p D) {t : ℝ} (hf : g.Flat D t) :
    average g = t := by
  rw [average,hf.area,hd.len,mul_div_cancel_left₀ _ (log_prime_pos p).ne']

theorem avg_curved (L : Series u) (I : Sector) :
    Curved (fun g : Strip b => (tap (average g) : BProbe L I (fun _ => V))) := by
  intro t f g h hc Y _ _ y
  rw [raw_tap (avg_nonneg f),raw_tap (avg_nonneg g),raw_tap (avg_nonneg h),
    Probe.read_tap atom_typed,Probe.read_tap atom_typed,Probe.read_tap atom_typed]
  exact Read.interp_tap y (by rw [avg_chord hc,up_add,up_mul,up_mul])

def joint (j : ℕ) (g : Strip b) :=
  paired (B.bundle T I j g) (tap (average g) : BProbe L I (fun _ => V))

theorem curved (j : ℕ) : Curved (B.joint T I V j) := by
  intro t f g k hc Y _ _ y
  change Read.Interp t (read _ y) (read _ y) (read _ y)
  simp only [joint,read_paired]
  exact (B.interpolates T I j hc _).sup (avg_curved V L I hc _)

def slope (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (V : Type) (j : ℕ) :=
  (j:ℝ) * Module.finrank ℚ K + Real.log (Nat.card V) / Real.log p.val

theorem cap_joint (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (B.joint T I V j g).cap = slope p K V j * g.area := by
  rw [joint,cap_paired,cap_bundle T I B hs hj,cap_tap (avg_nonneg _),average,slope]
  ring

#print axioms curved
#print axioms cap_joint
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
