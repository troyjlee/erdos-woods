import OrdersShift

/-!
# Independent-order pivot volume at a fixed base frequency

Two lists encode the orders `i a + h` by multiplicities a and h.
`meanContact` is the contact form at mean multiplicities n a / 2 + h.
This is the unintegrated coefficient-frame identity of Lemma E2sym.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix NumberField OAI.NumberTheory.Beal.Jets
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable (P : Prism p E)
variable (D : Slot p E → Pairing P.R)
variable (L : List (Slot p E)) (T : Pairing P.R)
variable (H : List (Slot p E))

def meanContact (n : ℕ) :=
  (n/2:ℝ)^2 * interaction P L + (n/2:ℝ) * cross P H L + interaction P H

def listCharge (i : Slot p E) (N : Pairing P.R) (n : ℕ) :=
  ∑ l : Rows n, (P.w i (others P i H * rho n N l l) - n * depthShift P D i)

theorem row_sum (n : ℕ) :
    (∑ i : Rows n, (i.val : ℝ)) = rank n * (n/2:ℝ) := by
  have h : (∑ i ∈ Finset.range (n+1), (i:ℝ)) * 2 = ((n:ℝ)+1) * n := by
    rw [← Nat.cast_sum]
    exact_mod_cast show (∑ i ∈ Finset.range (n+1), i) * 2 = (n+1) * n by
      simpa using Finset.sum_range_id_mul_two (n+1)
  rw [Finset.sum_range] at h
  unfold rank
  linarith

variable {P D L T H} {i : Slot p E} {M A B : Pairing P.R}

theorem Pivot.quotient (k : Pivot P D L T i M A B)
    (H : List (Slot p E)) {n : ℕ} (r c : Rows n) :
    markers P H * rho n (D i * T * A) r c =
      P.eta i ^ (r.val * L.count i + H.count i) *
        (others P i H * rho n (M*A) r c) := by
  rw [markers_split P i, k.factor, mul_assoc (raise P _ _), rho_mul, raise, rho_diag, Matrix.diagonal_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
    mul_one, ← pow_mul, pow_add, Nat.mul_comm (L.count i)]
  ring

theorem Pivot.diag_ne (k : Pivot P D L T i M A B)
    {n : ℕ} (l : Rows n) : P.ev i (rho n (M*A) l l) ≠ 0 := by
  change ((rho n (M*A)).map (P.ev i)) l l ≠ 0
  rw [rho_map, diagonal ((P.ker i _).mpr k.clear)]
  exact mul_ne_zero (pow_ne_zero _ k.x) (pow_ne_zero _ k.y)

theorem Pivot.list_charge (k : Pivot P D L T i M A B) (hT : KernelBasis P D L T)
    (hD : P.ev i (D i).det ≠ 0) (H : List (Slot p E)) (n : ℕ) :
    listCharge P D H i (M*A) n =
      rank n * ((n/2:ℝ) * prior P i L + prior P i H) := by
  calc
    _ = ∑ l : Rows n, (prior P i H +
          (l.val * first P D i (M*A) + (n-l.val:ℝ) * (prior P i L - first P D i (M*A)))) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [P.w_mul (others_ne P i H) (k.diag_ne l), ← k.diag_exact hT hD l,
          diagonalValue, prior]
        ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          row_sum, Finset.sum_const, Finset.card_univ, Rows, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        unfold rank
        ring

/-- An execution of the common-layer part, retaining the same carrier
kernel matrix while the additional scalar factor grows. -/
inductive FullLists (P : Prism p E) (D : Slot p E → Pairing P.R)
    (L : List (Slot p E)) (T : Pairing P.R) : List (Slot p E) → (ℕ → ℝ) → Prop
| start : FullLists P D L T [] (fun _ => 0)
| append {H u i M A B} (past : FullLists P D L T H u) (k : Pivot P D L T i M A B) :
    FullLists P D L T (i :: H) (fun n => u n + listCharge P D H i (M*A) n)

theorem FullLists.cost {u : ℕ → ℝ} (f : FullLists P D L T H u) (hT : KernelBasis P D L T)
    (hD : ∀ j, P.ev j (D j).det ≠ 0) (n : ℕ) :
    u n = rank n * ((n/2:ℝ) * cross P H L + interaction P H) := by
  induction f with
  | start => simp
  | append past k ih =>
    dsimp only
    rw [ih, k.list_charge hT (hD _), cross_cons, interaction_cons]
    ring

theorem full_exists (hT : KernelBasis P D L T) (hD : ∀ i, P.ev i (D i).det ≠ 0)
    (H : List (Slot p E)) : ∃ u, FullLists P D L T H u := by
  induction H with
  | nil => exact ⟨_,FullLists.start⟩
  | cons i H ih =>
    obtain ⟨u,f⟩ := ih
    obtain ⟨_,_,_,k⟩ := exists_pivot P D L T hT i (hD i)
    exact ⟨_,FullLists.append f k⟩

/-- Exact simultaneous kernel and discounted pivot sum with no
restriction on the number of shifts or the sizes of the orders. -/
theorem volume (P : Prism p E) (D : Slot p E → Pairing P.R)
    (hD : ∀ i, P.ev i (D i).det ≠ 0) (L H : List (Slot p E)) :
    ∃ T x y u, History P D L T x y ∧ FullLists P D L T H u ∧
      (∀ n (z : Rows n → P.R), shifted P D L H z ↔
        ∃ c, z = rho n T *ᵥ (markers P H • c)) ∧
      ∀ n : ℕ, y n + u n =
        J n * (x - interaction P L / 2) + rank n * meanContact P L H n := by
  obtain ⟨T,x,y,hist⟩ := history_exists P D hD L
  obtain ⟨u,full⟩ := full_exists hist.basis hD H
  refine ⟨T,x,y,u,hist,full,shifted_basis P D L T H hist.basis hD, fun n => ?_⟩
  rw [hist.cost hD n, full.cost hist.basis hD n, meanContact]
  ring

#print axioms volume
end ErdosWoods.Comparison.Orders.Symmetric
