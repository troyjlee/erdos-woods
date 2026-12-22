import OrdersAccount

/-!
# The joint order test on one base strip

The total of all the actual OAI frame readings has precisely the expected
volume, with the first-coordinate determinant and the scalar contact
correction from the same symmetric history. The chosen history and its
first-coordinate contribution are independent of n and of the precision.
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
variable {x : ℝ} {y u' : ℕ → ℝ}

theorem history_account (hN : History P F l N x y)
    (hs : ∀ s ∈ l, s.1 ≤ b.shifts) (hb : 2*(n*l.length) ≤ b.n) :
    Account T I F l [] N n (y n + clearance P F l [] n) := by
  induction hN with
  | start =>
    simpa [clearance] using beginAccount T I F n
  | @append l N x y s M A B hp k ih =>
    have he := ih (fun i hi => hs i (List.mem_cons_of_mem s hi))
      (by simp only [List.length_cons, Nat.mul_succ] at hb; omega)
    have hk := pass_main T I he k (hs s (by simp)) (by simpa using hb)
    rw [charge_main P F] at hk
    convert hk using 1
    simp only [clearance,List.map_cons,List.sum_cons]
    ring

theorem shift_account (hN : History P F l N x y) (ha : FullLists P F l N h u')
    (hs : ∀ s ∈ l++h, s.1 ≤ b.shifts) (hb : 2*(n*l.length+h.length) ≤ b.n) :
    Account T I F l h N n (y n + u' n + clearance P F l h n) := by
  induction ha with
  | start =>
    simpa using history_account T I hN (by simpa using hs) (by simpa using hb : 2*(n*l.length) ≤ b.n)
  | @append h u' s M A B hp k ih =>
    have he := ih (fun i hi => hs i (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto))
      (by simp only [List.length_cons] at hb; omega)
    have hk := pass_shift T I he k (hs s (by simp)) hb
    rw [charge_shift P F] at hk
    convert hk using 1
    simp only [clearance,List.map_cons,List.sum_cons]
    ring

def expense (P : Prism p K) (F : Jets.Slot p K → Pairing P.R)
    (l h : List (Jets.Slot p K)) (x : ℝ) (n : ℕ) :=
  J n * (x - interaction P l / 2) + rank n * meanContact P l h n + clearance P F l h n

/-- The identity includes exactly the correction for integral row representatives. -/
theorem measured (hN : History P F l N x y) (hF : ∀ i, P.ev i (F i).det ≠ 0)
    (hs : ∀ s ∈ l++h, s.1 ≤ b.shifts) (hb : 2*(n*l.length+h.length) ≤ b.n) :
    Account T I F l h N n (expense P F l h x n) := by
  obtain ⟨e,he⟩ := full_exists hN.basis hF h
  have hm := shift_account T I hN he hs hb
  rw [hN.cost hF,he.cost hN.basis hF] at hm
  convert hm using 1
  unfold expense meanContact
  ring

theorem simultaneous (P : Prism p K) (F : Jets.Slot p K → Pairing P.R)
    (hF : ∀ i, P.ev i (F i).det ≠ 0) (l : List (Jets.Slot p K)) :
    ∃ x : ℝ, ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p}
      (T : Frame L P b) (I : Sector) (h : List (Jets.Slot p K)) (n : ℕ)
      (g : Strip b) (D : Band), (∀ s ∈ l++h, s.1 ≤ b.shifts) →
      2*(n*l.length + h.length) ≤ b.n → g.High D (expense P F l h x n) →
      (gallery T I F l h n g).cap =
        volumeWeight l h n * g.area - D.width * expense P F l h x n := by
  obtain ⟨N,x,y,hN⟩ := history_exists P F hF l
  exact ⟨x, fun T I _ _ _ _ hs hb hg => ((measured T I hN hF hs hb).measure hg).2⟩

#print axioms simultaneous
end ErdosWoods.Comparison.Orders.Jet
