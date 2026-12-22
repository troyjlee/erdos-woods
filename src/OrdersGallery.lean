import OrdersRows
import OrdersVolume

/-!
# Simultaneous symmetric measurements over several slots

Each occurrence of a slot in l raises the order of the row indexed by
a by a.val. Each occurrence in h raises all rows by one. No disjointness
of those lists is assumed. At the given slot, a rank-two pivot gives
exactly the triangular input of the whole-row pricing law.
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

def order (l h : List (Jets.Slot p K)) (s : Jets.Slot p K) (a : Rows n) :=
  a.val * l.count s + h.count s

def gallery (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K))
    (n : ℕ) (g : Strip b) :=
  (l++h).toFinset.sup fun s => rows T I s (rho n (F s)) (order l h s) g

def chart (P : Prism p K) (N : Pairing P.R) (h : List (Jets.Slot p K)) (n : ℕ) :=
  markers P h • rho n N

def reduced (P : Prism p K) (s : Jets.Slot p K) (N : Pairing P.R)
    (h : List (Jets.Slot p K)) (n : ℕ) :=
  others P s h • rho n N

theorem triangular (k : Pivot P F l N s M A B) (h : List (Jets.Slot p K)) (n : ℕ) :
    Triangular P s (reduced P s (M*A) h n) where
  entry a j := (entry_dvd k.clear a j).mul_left _
  nz a := by
    rw [reduced,Matrix.smul_apply,smul_eq_mul,map_mul]
    exact mul_ne_zero (others_ne P s h) (k.diag_ne a)

theorem factor (k : Pivot P F l N s M A B) (h : List (Jets.Slot p K)) (n : ℕ) :
    rho n (F s) * (chart P N h n * rho n A) =
      shifts P s (order l h s) * reduced P s (M*A) h n := by
  rw [chart, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← rho_mul, ← rho_mul]
  ext a j
  rw [Matrix.smul_apply, smul_eq_mul, shifts, Matrix.diagonal_mul, order,
    reduced, Matrix.smul_apply, smul_eq_mul]
  exact k.quotient h a j

theorem gallery_rows (hs : s.1 ≤ b.shifts) (F : Jets.Slot p K → Pairing P.R)
    (l h : List (Jets.Slot p K)) (n : ℕ) (g : Strip b) :
    rows T I s (rho n (F s)) (order l h s) g ≤ gallery T I F l h n g := by
  by_cases hx : s ∈ (l++h).toFinset
  · exact Finset.le_sup (f := fun i => rows T I i (rho n (F i)) (order l h i) g) hx
  · simp at hx
    have ho : (order l h s : Rows n → ℕ) = 0 := by
      ext k
      simp [order,List.count_eq_zero_of_not_mem hx.1,List.count_eq_zero_of_not_mem hx.2]
    rw [ho, rows_zero T I hs]
    exact bot_le

theorem gallery_update {l' h' : List (Jets.Slot p K)}
    (hs : s.1 ≤ b.shifts) (F : Jets.Slot p K → Pairing P.R) (n : ℕ) (g : Strip b)
    (he : ∀ i, s ≠ i → (i ∈ l++h ↔ i ∈ l'++h') ∧ l.count i = l'.count i ∧ h.count i = h'.count i)
    (hu : ∀ a : Rows n, order l h s a ≤ order l' h' s a)
    (hb : ∀ a : Rows n, 2 * order l' h' s a ≤ b.n) :
    gallery T I F l' h' n g =
      rows T I s (rho n (F s)) (order l' h' s) g ⊔ gallery T I F l h n g := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    by_cases hsi : s = i
    · subst i
      exact le_sup_left
    obtain ⟨hm,hl,hh⟩ := he i hsi
    have hw := hm.mpr (List.mem_toFinset.mp hi)
    change rows T I i (rho n (F i)) (order l' h' i) g ≤ _
    have hh' : (order l' h' i : Rows n → ℕ) = order l h i := by funext k; simp [order,hl,hh]
    rw [hh']
    exact le_sup_of_le_right (Finset.le_sup
      (f := fun k => rows T I k (rho n (F k)) (order l h k) g) (List.mem_toFinset.mpr hw))
  · refine sup_le (gallery_rows T I hs _ _ _ _ _) (Finset.sup_le fun i hi => ?_)
    by_cases hsi : s = i
    · subst i
      exact (rows_mono T I hs _ _ hb hu).trans (gallery_rows T I hs _ _ _ _ _)
    obtain ⟨hm,hl,hh⟩ := he i hsi
    have hw := hm.mp (List.mem_toFinset.mp hi)
    change rows T I i (rho n (F i)) (order l h i) g ≤ _
    have hh' : (order l h i : Rows n → ℕ) = order l' h' i := by funext k; simp [order,hl,hh]
    rw [hh']
    exact Finset.le_sup (f := fun k => rows T I k (rho n (F k)) (order l' h' k) g)
      (List.mem_toFinset.mpr hw)

#print axioms factor
#print axioms gallery_update
end ErdosWoods.Comparison.Orders.Jet
