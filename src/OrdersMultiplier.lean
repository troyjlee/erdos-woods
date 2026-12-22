import OrdersConditionalCost

/-!
# Arbitrary common multipliers in a finite-place test

The prefix modulus entering the common-probe argument is not required
to have an n-th root. Instead of scaling the two-dimensional chart,
scale the *individual* observed rows. This changes the pivot price,
and leaves the elimination matrix unchanged.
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
variable {a : P.R}

def multiplied (T : Frame L P b) (a : P.R) {r : Type} [Fintype r] [DecidableEq r] :=
  act T.C (a • (1 : Matrix r r P.R))

theorem rows_mul (s : Jets.Slot p K) (F : Block P.R n)
    (d : Rows n → ℕ) (g : Strip b) (a : P.R) :
    (rows T I s F d g).pull (multiplied T a) = rows T I s (a • F) d g := by
  simp only [rows,read,multiplied,pull_finset_sup,row_comp T.C]
  apply Finset.sup_congr rfl
  intro k _
  rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  rfl

theorem scalar_triangular (ha : P.ev s a ≠ 0) {D : Block P.R n}
    (ht : Triangular P s D) : Triangular P s (a • D) where
  entry i j := (ht.entry i j).mul_left _
  nz i := by
    rw [Matrix.smul_apply,smul_eq_mul,map_mul]
    exact mul_ne_zero ha (ht.nz _)

theorem scalar_bill (ha : P.ev s a ≠ 0) {D : Block P.R n}
    (ht : Triangular P s D) (d : Rows n → ℕ) :
    bill P s (a • D) d = bill P s D d + (∑ i, d i : ℕ) * P.w s a := by
  rw [bill,bill,Nat.cast_sum,Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,P.w_mul ha (ht.nz _)]
  ring

def prefixLoss (P : Prism p K) (l h : List (Jets.Slot p K)) (n : ℕ) (a : P.R) :=
  rank n * ((n/2:ℝ) * (l.map (fun s => P.w s a)).sum +
    (h.map (fun s => P.w s a)).sum)

def incurred (T : Frame L P b) (I : Sector)
    (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K))
    (n : ℕ) (g : Strip b) (a : P.R) :=
  (gallery T I F l h n g).pull (multiplied T a)

structure Prefix (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K))
    (N : Pairing P.R) (n : ℕ) (a : P.R) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  measure {g : Strip b} {D : Band} (hg : g.High D c) :
    Resolves T I g (incurred T I F l h n g a) (chart P N h n) c ∧
    (incurred T I F l h n g a).cap = volumeWeight l h n * g.area - D.width*c

theorem start_prefix (F : Jets.Slot p K → Pairing P.R) (n : ℕ) (a : P.R) :
    Prefix T I F [] [] 1 n a 0 where
  nonneg := le_rfl
  measure {g} {D} _ := by
    simpa [incurred,gallery,chart,markers,rho_one,volumeWeight] using start T I (r := Rows n) g

theorem advance_prefix {l' h' : List (Jets.Slot p K)} {N' A' B' : Pairing P.R}
    {d : Rows n → ℕ} (ha : P.ev s a ≠ 0)
    (h0 : Prefix T I F l h N n a c) (k : Pivot P F l N s M A B)
    (hs : s.1 ≤ b.shifts) (hb : 2*(n*l'.length + h'.length) ≤ b.n)
    (hd : Stair d) (he : ∀ i, s ≠ i →
      (i ∈ l++h ↔ i ∈ l'++h') ∧ l.count i = l'.count i ∧ h.count i = h'.count i)
    (hn : (order l' h' s : Rows n → ℕ) = order l h s + d)
    (hm : chart P N' h' n = chart P N h n * rho n A * shifts P s d * rho n A')
    (hi : A' * B' = 1)
    (hw : volumeWeight l' h' n = volumeWeight l h n + (∑ i, d i : ℕ)) :
    Prefix T I F l' h' N' n a
      (c + (bill P s (reduced P s (M*A) h n) d + (∑ i, d i : ℕ) * P.w s a)) := by
  rw [← scalar_bill ha (triangular k h n)]
  refine ⟨add_nonneg h0.nonneg (bill_nonneg ..), ?_⟩
  intro g D hg
  obtain ⟨h1,h2⟩ := h0.measure (hg.mono (le_add_of_nonneg_right (bill_nonneg ..)))
  have h3 := change T I (rho_inv n k.left) h1
  have hp := limit_order l' h' s hb
  have ht := hp
  rw [hn] at ht
  have hle (i : Rows n) : order l h s i ≤ order l' h' s i := by
    rw [hn,Pi.add_apply]
    exact Nat.le_add_right _ _
  have hf : (a • rho n (F s)) * (chart P N h n * rho n A) =
      shifts P s (order l h s) * (a • reduced P s (M*A) h n) := by
    rw [Matrix.smul_mul, factor k, Matrix.mul_smul]
  have hpull := pull_mono (multiplied T a) (gallery_rows T I hs F l h n g)
  rw [rows_mul] at hpull
  obtain ⟨ht1,ht2⟩ := price T I hs hf (scalar_triangular ha (triangular k h n)) h3
    h0.nonneg hpull hd ht hg
  rw [incurred,gallery_update T I hs F n g he hle hp,pull_sup,rows_mul,hn,hm,hw]
  refine ⟨change T I (rho_inv n hi) ht1, ?_⟩
  unfold incurred at ht2 h2
  rw [ht2,h2]
  ring

#print axioms advance_prefix
end ErdosWoods.Comparison.Orders.Jet
