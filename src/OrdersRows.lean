import OrdersElimination
import OrdersStaircase

/-!
# Whole-row tests at one slot

The chart exposed by a rank-two pivot is lower triangular modulo the
slot parameter, with divisibility growing as the distance to the diagonal.
This strength allows the orders to increase by any staircase of step ≤ 1.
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
open scoped Matrix
variable {n : ℕ} {D : Band} {c : ℝ}
variable {M F B : Matrix (Rows n) (Rows n) P.R} {m d : Rows n → ℕ}
variable {Q : BProbe L I (fun i => Rows n → T.X i)}

def rows (s : Jets.Slot p K) (F : Matrix (Rows n) (Rows n) P.R)
    (m : Rows n → ℕ) (g : Strip b) :=
  Finset.univ.sup fun a => read T I s (m a) (F a) g

theorem read_le_rows (s : Jets.Slot p K) (F : Matrix (Rows n) (Rows n) P.R)
    (m : Rows n → ℕ) (g : Strip b) (a : Rows n) :
    read T I s (m a) (F a) g ≤ rows T I s F m g :=
  Finset.le_sup (f := fun a => read T I s (m a) (F a) g) (Finset.mem_univ _)

theorem rows_mono (hs : s.1 ≤ b.shifts) (F : Matrix (Rows n) (Rows n) P.R)
    (g : Strip b) (hd : ∀ a, 2*d a ≤ b.n) (hmd : ∀ a, m a ≤ d a) :
    rows T I s F m g ≤ rows T I s F d g := by
  exact Finset.sup_mono_fun fun a _ => pull_mono _ (depth_mono T I hs (hd a) (hmd a) g)

theorem rows_zero (hs : s.1 ≤ b.shifts) (F : Matrix (Rows n) (Rows n) P.R)
    (g : Strip b) : rows T I s F 0 g = ⊥ := by
  refine le_bot_iff.mp (Finset.sup_le fun a _ => ?_)
  simp [read,T.jet_zero I hs]

theorem rows_bump (hs : s.1 ≤ b.shifts) (F : Matrix (Rows n) (Rows n) P.R)
    (g : Strip b) (a : Rows n) (hb : ∀ k, 2*(m k + bump d a k) ≤ b.n) :
    rows T I s F (m + bump d a) g =
      read T I s (m a+d a+1) (F a) g ⊔ rows T I s F (m+d) g := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    by_cases hk : k = a
    · subst k
      simp [add_assoc]
    · rw [Pi.add_apply, bump_other d hk]
      exact (read_le_rows T I s F (m+d) g k).trans le_sup_right
  · apply sup_le
    · simpa [add_assoc] using read_le_rows T I s F (m + bump d a) g a
    · exact rows_mono T I hs F g hb (fun k => Nat.add_le_add_left
        (Nat.le_add_right (d k) _) (m k))

def shifts (P : Prism p K) (s : Jets.Slot p K) (d : Rows n → ℕ) :
    Matrix (Rows n) (Rows n) P.R := Matrix.diagonal fun k => P.eta s ^ d k

@[simp] theorem shifts_zero (P : Prism p K) (s : Jets.Slot p K) :
    shifts P s (0 : Rows n → ℕ) = 1 := by
  ext a k
  simp [shifts, Matrix.diagonal_apply, Matrix.one_apply]

theorem shifts_bump (P : Prism p K) (s : Jets.Slot p K) (d : Rows n → ℕ) (a : Rows n) :
    shifts P s (bump d a) = shifts P s d * scaleAt (P := P) s a := by
  rw [shifts, shifts, scaleAt, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : k = a <;> simp [bump,h,pow_succ]

def bill (P : Prism p K) (s : Jets.Slot p K) (B : Matrix (Rows n) (Rows n) P.R)
    (d : Rows n → ℕ) : ℝ := ∑ a, (d a : ℝ) * P.w s (B a a)

theorem bill_nonneg (P : Prism p K) (s : Jets.Slot p K)
    (B : Matrix (Rows n) (Rows n) P.R) (d : Rows n → ℕ) :
    0 ≤ bill P s B d := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg _ _)

theorem bill_bump (P : Prism p K) (s : Jets.Slot p K) (B : Matrix (Rows n) (Rows n) P.R)
    (d : Rows n → ℕ) (a : Rows n) :
    bill P s B (bump d a) = bill P s B d + P.w s (B a a) := by
  simp [bill,bump,add_mul,Finset.sum_add_distrib,ite_mul]

structure Triangular (P : Prism p K) (s : Jets.Slot p K)
    (B : Matrix (Rows n) (Rows n) P.R) : Prop where
  entry (a k) : P.eta s ^ (a.val - k.val) ∣ B a k
  nz (a) : P.ev s (B a a) ≠ 0

theorem next_leading (hf : F * M = shifts P s m * B) (ht : Triangular P s B)
    {a : Rows n} (he : Stair (bump d a)) :
    Leading (P := P) s (m a+d a) (F a) (M * shifts P s d) a (B a a) := by
  have row_eq (k : Rows n) : (F a ᵥ* (M * shifts P s d)) k =
      P.eta s ^ (m a + d k) * B a k := by
    change (F * (M * shifts P s d)) a k = _
    rw [← Matrix.mul_assoc, hf, shifts, shifts, Matrix.mul_diagonal, Matrix.diagonal_mul, pow_add]
    ring
  refine ⟨row_eq a, ht.nz a, ?_⟩
  intro k hk
  have hx := he a k
  rw [bump_self, bump_other _ hk] at hx
  rw [row_eq]
  refine dvd_trans (pow_dvd_pow _ (show m a+d a+1 ≤ (m a+d k)+(a.val-k.val) by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (ht.entry _ _)

/-- Exact increase in capacity and update of the chart for all rows in
one slot. Neither the row offsets nor the incoming orders need be equal. -/
theorem price (hs : s.1 ≤ b.shifts) (hf : F * M = shifts P s m * B)
    (ht : Triangular P s B) (hQ : Resolves T I g Q M c) (hc : 0 ≤ c)
    (hold : rows T I s F m g ≤ Q) (hd : Stair d)
    (hb : ∀ a, 2*(m a + d a) ≤ b.n) (hg : g.High D (c + bill P s B d)) :
    Resolves T I g (rows T I s F (m+d) g ⊔ Q) (M * shifts P s d) (c + bill P s B d) ∧
    (rows T I s F (m+d) g ⊔ Q).cap =
      Q.cap + (∑ a, d a : ℕ) * g.area - D.width * bill P s B d := by
  revert hb hg
  refine Stair.induct (motive := fun d =>
    (∀ a, 2*(m a + d a) ≤ b.n) → g.High D (c + bill P s B d) →
    Resolves T I g (rows T I s F (m+d) g ⊔ Q) (M * shifts P s d) (c + bill P s B d) ∧
    (rows T I s F (m+d) g ⊔ Q).cap =
      Q.cap + (∑ a, d a : ℕ) * g.area - D.width * bill P s B d) ?_ ?_ d hd
  · intro _ _
    simpa [bill, sup_eq_right.mpr hold] using hQ
  · intro e a he ih hb hg
    have hw := P.w_nonneg s (B a a)
    rw [bill_bump, ← add_assoc] at hg
    have hbe (k : Rows n) : 2*(m k+e k) ≤ b.n := by
      have hk := hb k
      unfold bump at hk
      omega
    obtain ⟨hu,hv⟩ := ih hbe (hg.mono (le_add_of_nonneg_right hw))
    have hr := next_leading hf ht he
    have hp : 2*(m a+e a+1) ≤ b.n := by
      simpa [add_assoc] using hb a
    have hn := add_nonneg hc (bill_nonneg P s B e)
    have ho := (read_le_rows T I s F (m+e) g a).trans
      (show rows T I s F (m+e) g ≤ rows T I s F (m+e) g ⊔ Q from le_sup_left)
    rw [rows_bump T I hs F g a hb, sup_assoc, shifts_bump, ← Matrix.mul_assoc, bill_bump, ← add_assoc]
    refine ⟨advance T I hs hp hr hu hn, ?_⟩
    rw [increment T I hs hp hr hu hn hg ho, hv, bump_sum]
    push_cast
    ring

#print axioms next_leading
#print axioms price
end ErdosWoods.Comparison.Orders.Jet
