import OrdersLayers

/-!
# The symmetric pivot sum on a whole finite list of slots

Each charge below is measured on an actual diagonal entry in the prism.
Subtracting half the input determinant removes a common clearing factor.
The same execution works for all symmetric powers at once.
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

def depthShift (i : Slot p E) := P.w i (D i).det / 2

def first (i : Slot p E) (N : Pairing P.R) := P.w i (N 0 0) - depthShift P D i

def diagonalValue (i : Slot p E) (N : Pairing P.R) {n : ℕ} (l : Rows n) :=
    P.w i (rho n N l l) - n * depthShift P D i

/-- Each diagonal entry occurs at offsets b with b < l. -/
def charge (i : Slot p E) (N : Pairing P.R) (n : ℕ) :=
    ∑ l : Rows n, (l.val : ℝ) * diagonalValue P D i N l

variable {P D L T} {i : Slot p E} {M A B : Pairing P.R}

theorem Pivot.diag (k : Pivot P D L T i M A B) {n : ℕ} (l : Rows n) :
    P.w i (rho n (M * A) l l) =
      l.val * P.w i ((M*A) 0 0) + (n-l.val:ℝ) * P.w i ((M*A) 1 1) := by
  let N := M*A
  have h : P.ev i (rho n N l l) = P.ev i (N 0 0 ^ l.val * N 1 1 ^ (n-l.val)) := by
    change ((rho n N).map (P.ev i)) l l = _
    rw [rho_map, diagonal ((P.ker i _).mpr k.clear), map_mul, map_pow, map_pow]
    rfl
  have hw : P.w i (rho n N l l) = P.w i (N 0 0 ^ l.val * N 1 1 ^ (n-l.val)) :=
    by unfold Prism.w; rw [h]
  rw [show M*A = N from rfl, hw,
    P.w_mul (by rw [map_pow]; exact pow_ne_zero _ k.x)
      (by rw [map_pow]; exact pow_ne_zero _ k.y),
    P.w_pow, P.w_pow, Nat.cast_sub (by omega : l.val ≤ n)]

theorem Pivot.diag_sum (k : Pivot P D L T i M A B) (hT : KernelBasis P D L T)
    (hD : P.ev i (D i).det ≠ 0) :
    P.w i ((M*A) 0 0) + P.w i ((M*A) 1 1) =
      prior P i L + 2 * depthShift P D i := by
  have hd : (M*A).det = (D i).det * others P i L := by
    rw [Matrix.det_mul, k.det, mul_one, det_remaining P D L T hT.determinant i M k.factor]
  have hw : P.w i ((M*A) 0 0 * (M*A) 1 1) = P.w i (M*A).det := by
    unfold Prism.w
    rw [map_mul, det_split P i k.clear]
  rw [← P.w_mul k.x k.y, hw, hd, P.w_mul hD (others_ne P i L)]
  unfold prior depthShift
  ring

theorem Pivot.diag_exact (k : Pivot P D L T i M A B) (hT : KernelBasis P D L T)
    (hD : P.ev i (D i).det ≠ 0) {n : ℕ} (l : Rows n) :
    diagonalValue P D i (M*A) l =
      l.val * first P D i (M*A) + (n-l.val:ℝ) * (prior P i L - first P D i (M*A)) := by
  unfold diagonalValue first
  rw [k.diag]
  linear_combination ((n:ℝ)-l.val) * k.diag_sum hT hD

theorem Pivot.charge_eq (k : Pivot P D L T i M A B) (hT : KernelBasis P D L T)
    (hD : P.ev i (D i).det ≠ 0) (n : ℕ) :
    charge P D i (M*A) n =
      J n * (first P D i (M*A) - prior P i L / 2) +
        rank n * (n/2:ℝ)^2 * prior P i L := by
  have h := pivot n (first P D i (M*A)) (prior P i L)
  rw [Finset.sum_range] at h
  simp only [charge, k.diag_exact hT hD]
  exact h

variable (P D)

/-- A history records all matrix operations in a run of descending
layer pivots. `x` records the first-row cost and `y n` the degree-n cost. -/
inductive History : List (Slot p E) → Pairing P.R → ℝ → (ℕ → ℝ) → Prop
| start : History [] 1 0 (fun _ => 0)
| append {L T x y i M A B} (past : History L T x y) (k : Pivot P D L T i M A B) :
    History (i :: L) (T * A * raise P i 1)
      (x + first P D i (M*A)) (fun n => y n + charge P D i (M*A) n)

variable {P D} {x : ℝ} {y : ℕ → ℝ}

theorem History.basis (h : History P D L T x y) : KernelBasis P D L T := by
  induction h with
  | start => exact empty_basis P D
  | append _ k ih => exact k.advance ih

theorem History.cost (h : History P D L T x y) (hD : ∀ j, P.ev j (D j).det ≠ 0) (n : ℕ) :
    y n = J n * (x - interaction P L / 2) + rank n * (n/2:ℝ)^2 * interaction P L := by
  induction h with
  | start => simp
  | append past k ih =>
    dsimp only
    rw [ih, k.charge_eq past.basis (hD _), interaction_cons]
    ring

theorem history_exists (P : Prism p E) (D : Slot p E → Pairing P.R)
    (hD : ∀ i, P.ev i (D i).det ≠ 0) (L : List (Slot p E)) :
    ∃ T x y, History P D L T x y := by
  induction L with
  | nil => exact ⟨_,_,_,History.start⟩
  | cons i L ih =>
    obtain ⟨T,x,y,h⟩ := ih
    obtain ⟨M,A,B,k⟩ := exists_pivot P D L T h.basis i (hD i)
    exact ⟨_,_,_,History.append h k⟩

#print axioms history_exists
#print axioms History.basis
#print axioms History.cost
end ErdosWoods.Comparison.Orders.Symmetric
