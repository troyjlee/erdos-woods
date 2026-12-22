import OrdersMultiplier

/-!
# Prefix loss for an arbitrary shifted profile

The contribution of a common multiplier at a slot is its valuation times
the number of orders at that slot, exactly as for independent scalar
markers. Thus it cancels between separate and joint measurements.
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
variable {a : P.R} {x : ℝ} {y u' : ℕ → ℝ}

theorem prefix_main (ha : P.ev s a ≠ 0) (h0 : Prefix T I F l [] N n a c)
    (k : Pivot P F l N s M A B) (hs : s.1 ≤ b.shifts)
    (hb : 2*(n*(s::l).length) ≤ b.n) :
    Prefix T I F (s::l) [] (N * A * raise P s 1) n a
      (c + (bill P s (reduced P s (M*A) [] n) Fin.val + rank n * (n/2:ℝ) * P.w s a)) := by
  rw [← row_sum n, ← Nat.cast_sum]
  refine advance_prefix T I (A' := 1) (B' := 1) ha h0 k hs
    (by simpa using hb) (stair_index n) ?_ ?_ ?_ (one_mul _) (weight_main s l n)
  · intro i hsi
    simp [List.count_cons_of_ne hsi, Ne.symm hsi]
  · funext j
    simp [order,Nat.mul_succ]
  · rw [chart_main, rho_one, Matrix.mul_one]

theorem prefix_shift (ha : P.ev s a ≠ 0) (h0 : Prefix T I F l h N n a c)
    (k : Pivot P F l N s M A B) (hs : s.1 ≤ b.shifts)
    (hb : 2*(n*l.length+(s::h).length) ≤ b.n) :
    Prefix T I F l (s::h) N n a
      (c + (bill P s (reduced P s (M*A) h n) (fun _ => 1) + rank n * P.w s a)) := by
  have hw : rank n = (∑ _i : Rows n, 1 : ℕ) := by
    simp [rank, ErdosWoods.Comparison.Orders.Symmetric.Rows]
  rw [hw]
  refine advance_prefix T I ha h0 k hs hb (stair_const n 1) ?_ ?_ ?_ k.right (weight_shift s l h n)
  · intro i hsi
    simp [List.count_cons_of_ne hsi, Ne.symm hsi]
  · funext j
    simp [order,Nat.add_assoc]
  · rw [← chart_shift, Matrix.mul_assoc, rho_inv n k.left, Matrix.mul_one]

theorem history_prefix (ha : ∀ i, P.ev i a ≠ 0) (hN : History P F l N x y)
    (hs : ∀ s ∈ l, s.1 ≤ b.shifts) (hb : 2*(n*l.length) ≤ b.n) :
    Prefix T I F l [] N n a (y n + clearance P F l [] n + prefixLoss P l [] n a) := by
  induction hN with
  | start =>
    simpa [clearance,prefixLoss] using start_prefix T I F n a
  | @append l N x y s M A B hp k ih =>
    have he := ih (fun i hi => hs i (List.mem_cons_of_mem s hi))
      (by simp only [List.length_cons, Nat.mul_succ] at hb; omega)
    have hk := prefix_main T I (ha s) he k (hs s (by simp)) hb
    rw [charge_main P F] at hk
    convert hk using 1
    simp only [clearance,prefixLoss,List.map_cons,List.sum_cons]
    ring

theorem shift_prefix (ha : ∀ i, P.ev i a ≠ 0) (hN : History P F l N x y)
    (hf : FullLists P F l N h u') (hs : ∀ s ∈ l++h, s.1 ≤ b.shifts)
    (hb : 2*(n*l.length+h.length) ≤ b.n) :
    Prefix T I F l h N n a (y n + u' n + clearance P F l h n + prefixLoss P l h n a) := by
  induction hf with
  | start =>
    simpa using history_prefix T I ha hN (by simpa using hs) (by simpa using hb : 2*(n*l.length) ≤ b.n)
  | @append h u' s M A B hp k ih =>
    have he := ih (fun i hi => hs i (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto))
      (by simp only [List.length_cons] at hb; omega)
    have hk := prefix_shift T I (ha s) he k (hs s (by simp)) hb
    rw [charge_shift P F] at hk
    convert hk using 1
    simp only [clearance,prefixLoss,List.map_cons,List.sum_cons]
    ring

theorem measured_prefix (ha : ∀ i, P.ev i a ≠ 0) (hN : History P F l N x y)
    (hF : ∀ i, P.ev i (F i).det ≠ 0)
    (hs : ∀ s ∈ l++h, s.1 ≤ b.shifts) (hb : 2*(n*l.length+h.length) ≤ b.n) :
    Prefix T I F l h N n a (expense P F l h x n + prefixLoss P l h n a) := by
  obtain ⟨e,he⟩ := full_exists hN.basis hF h
  have hm := shift_prefix T I ha hN he hs hb
  rw [hN.cost hF,he.cost hN.basis hF] at hm
  convert hm using 1
  unfold expense meanContact
  ring

#print axioms measured_prefix
end ErdosWoods.Comparison.Orders.Jet
