import OrdersCharges

/-!
# Accounting for a finite history of genuine row tests

The same capacity identity survives all occurrences of different primes
and offsets in a common band. This module gives the incremental mechanism.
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
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}

structure Account (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K))
    (N : Pairing P.R) (n : ℕ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  measure {g : Strip b} {D : Band} (hg : g.High D c) :
    Resolves T I g (gallery T I F l h n g) (chart P N h n) c ∧
    (gallery T I F l h n g).cap = volumeWeight l h n * g.area - D.width*c

theorem beginAccount (F : Jets.Slot p K → Pairing P.R) (n : ℕ) :
    Account T I F [] [] 1 n 0 where
  nonneg := le_rfl
  measure {g} {D} _ := by
    simpa [gallery,chart,markers,rho_one,volumeWeight] using start T I (r := Rows n) g

theorem pass {l' h' : List (Jets.Slot p K)} {N' A' B' : Pairing P.R} {d : Rows n → ℕ}
    (h0 : Account T I F l h N n c) (k : Pivot P F l N s M A B)
    (hs : s.1 ≤ b.shifts) (hb : 2*(n*l'.length + h'.length) ≤ b.n)
    (hd : Stair d) (he : ∀ i, s ≠ i →
      (i ∈ l++h ↔ i ∈ l'++h') ∧ l.count i = l'.count i ∧ h.count i = h'.count i)
    (hn : (order l' h' s : Rows n → ℕ) = order l h s + d)
    (hm : chart P N' h' n = chart P N h n * rho n A * shifts P s d * rho n A')
    (hi : A' * B' = 1)
    (hw : volumeWeight l' h' n = volumeWeight l h n + (∑ a, d a : ℕ)) :
    Account T I F l' h' N' n (c + bill P s (reduced P s (M*A) h n) d) := by
  refine ⟨add_nonneg h0.nonneg (bill_nonneg ..), ?_⟩
  intro g D hg
  obtain ⟨h1,h2⟩ := h0.measure (hg.mono (le_add_of_nonneg_right (bill_nonneg ..)))
  have h3 := change T I (rho_inv n k.left) h1
  have hp := limit_order l' h' s hb
  have ht := hp
  rw [hn] at ht
  have hle (a : Rows n) : order l h s a ≤ order l' h' s a := by
    rw [hn,Pi.add_apply]
    exact Nat.le_add_right _ _
  obtain ⟨ht1,ht2⟩ := price T I hs (factor k h n) (triangular k h n) h3 h0.nonneg
    (gallery_rows T I hs F l h n g) hd ht hg
  rw [gallery_update T I hs F n g he hle hp, hn, hm, hw]
  refine ⟨change T I (rho_inv n hi) ht1, ?_⟩
  rw [ht2,h2]
  ring

theorem pass_main (h0 : Account T I F l [] N n c) (k : Pivot P F l N s M A B)
    (hs : s.1 ≤ b.shifts) (hb : 2*(n*(s::l).length + 0) ≤ b.n) :
    Account T I F (s::l) [] (N * A * raise P s 1) n
      (c + bill P s (reduced P s (M*A) [] n) Fin.val) := by
  refine pass T I (A' := 1) (B' := 1) h0 k hs hb (stair_index n) ?_ ?_ ?_
    (one_mul _) (weight_main s l n)
  · intro i hsi
    simp [List.count_cons_of_ne hsi, Ne.symm hsi]
  · funext a
    simp [order,Nat.mul_succ]
  · rw [chart_main, rho_one, Matrix.mul_one]

theorem pass_shift (h0 : Account T I F l h N n c) (k : Pivot P F l N s M A B)
    (hs : s.1 ≤ b.shifts) (hb : 2*(n*l.length + (s::h).length) ≤ b.n) :
    Account T I F l (s::h) N n
      (c + bill P s (reduced P s (M*A) h n) (fun _ => 1)) := by
  refine pass T I h0 k hs hb (stair_const n 1) ?_ ?_ ?_ k.right (weight_shift s l h n)
  · intro i hsi
    simp [List.count_cons_of_ne hsi, Ne.symm hsi]
  · funext a
    simp [order,Nat.add_assoc]
  · rw [← chart_shift, Matrix.mul_assoc, rho_inv n k.left, Matrix.mul_one]

#print axioms pass_main
#print axioms pass_shift
end ErdosWoods.Comparison.Orders.Jet
