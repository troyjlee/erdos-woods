import OrdersSweepSlices

/-!
# A fundamental block with a variable shift

Changing the shift at the boundaries of the pieces affects neither the
mass nor the low-energy literal reading of the full block.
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


theorem block_cap {m : ℕ} (hs : m ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  have eq : T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
    ((T.full I hs g).ker_pow (by omega : j ≤ b.n)).symm
  rw [eq,Coeff.cap_ker,(T.full I hs g).loss_pow_eq (by omega : j ≤ b.n),T.loss_xi I hs]

def bundle (j : ℕ) (g : Strip b) :=
  univ.sup fun a => T.block I (B.offset a) j (B.slice a g)

theorem cap_bundle (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (B.bundle T I j g).cap = j * (Module.finrank ℚ K * g.area) := by
  have hm (a) : B.offset a ≤ b.shifts := by
    cases a with
    | none => exact Nat.zero_le _
    | some a => exact hs a
  rw [bundle,cap_sum T I _ (fun a => B.slice a g) _
    (fun _ _ _ _ h => B.separated _ h) (fun a _ => T.block_le I _ j _)]
  rw [← B.area g,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => block_cap T I (hm a) hj _

theorem interpolates (j : ℕ) : Curved (B.bundle T I j) := by
  intro t f g k hc Y _ _ y
  change Read.Interp t (read _ y) (read _ y) (read _ y)
  simp only [bundle,read_finset_sup]
  apply Read.interp_finset_sup
  intro a _
  have h : Curved (T.block I (B.offset a) j) := Curved.pull (T.interp_F I) _
  exact h (B.chord a hc) y

theorem bundle_low (hl : g.Low (threshold p b.shifts))
    (hs : ∀ a, B.shift a ≤ b.shifts) :
    B.bundle T I j g = T.C.star ((p.val : P.R)^(b.n-j)) (T.F I g) := by
  have hs' (a : Option A) : threshold p b.shifts ≤ threshold p (B.offset a) := by
    apply div_le_div_of_nonneg_left (log_prime_pos p).le
      (by have := p.prop.pos; positivity)
    exact pow_le_pow_right₀ (prime_gt p).le (by cases a; exact Nat.zero_le _; exact hs _)
  have h (a) : T.block I (B.offset a) j (B.slice a g) =
      T.C.star ((p.val : P.R)^(b.n-j)) (T.F I (B.slice a g)) := by
    symm
    have ht : (B.slice a g).Low (threshold p (B.offset a)) := fun r hr =>
      (mul_le_mul_of_nonneg_left (B.slice_le a g r) hr.le).trans ((hl r hr).trans (hs' a))
    exact T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I ht) (sub_dvd_pow_sub_pow ..))
  unfold bundle
  simp_rw [h]
  have hsup (S : Finset (Option A)) :
      (S.sup fun a => T.C.star ((p.val : P.R)^(b.n-j)) (T.F I (B.slice a g))) =
      T.C.star ((p.val : P.R)^(b.n-j)) (T.F I (S.sup (fun a => B.slice a g))) := by
    induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih => rw [Finset.sup_insert,Finset.sup_insert,ih,T.F_sup,Coeff.star_sup]
  rw [hsup,B.all_slices]

#print axioms bundle_low
#print axioms cap_bundle
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
