import OrdersContacts

/-!
# A simultaneous kernel basis at arbitrary orders

The input matrices `D i` contain the initial flags as well as the
two rows prescribed at slot i. Only the determinant evaluated at i
has to be nonzero. In particular, no conjugacy condition is imposed
between rows at different slots.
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

def raise (i : Slot p E) (j : ℕ) : Pairing P.R := Matrix.diagonal ![P.eta i ^ j, 1]

@[simp] theorem raise_det (i : Slot p E) (j : ℕ) : (raise P i j).det = P.eta i ^ j := by
  simp [raise]

theorem raise_mul (i : Slot p E) (j : ℕ) (M : Pairing P.R) (h : P.eta i ∣ M 0 1) :
    ∃ Q, raise P i j * M * raise P i 1 = raise P i (j+1) * Q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨!![M 0 0,z; M 1 0 * P.eta i, M 1 1], ?_⟩
  ext r c
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl <;>
    rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;>
      simp [raise, Matrix.mul_diagonal, Matrix.diagonal_mul, hz, pow_succ] <;> ring

theorem raise_vec (i : Slot p E) (n : ℕ) (x : Rows n → P.R) (l : Rows n) :
    (rho n (raise P i 1) *ᵥ x) l = P.eta i ^ l.val * x l := by
  rw [raise, rho_diag]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

theorem raise_iff (i : Slot p E) {n : ℕ} (x : Rows n → P.R) :
    (∀ l : Rows n, P.eta i ^ l.val ∣ x l) ↔
    ∃ y : Rows n → P.R, x = rho n (raise P i 1) *ᵥ y := by
  constructor
  · intro h
    choose y hy using h
    exact ⟨y, funext fun l => (hy l).trans (raise_vec P i n y l).symm⟩
  · rintro ⟨y,rfl⟩ l
    exact ⟨y l, raise_vec P i n y l⟩

def layers {n : ℕ} (x : Rows n → P.R) : Prop :=
  ∀ i (r : Rows n), P.eta i ^ (r.val * L.count i) ∣ (rho n (D i) *ᵥ x) r

theorem layers_cons (i : Slot p E) {n : ℕ} (x : Rows n → P.R) :
    layers P D (i :: L) x ↔ layers P D L x ∧
      ∀ r : Rows n, P.eta i ^ (r.val * (L.count i + 1)) ∣ (rho n (D i) *ᵥ x) r := by
  constructor
  · intro h
    refine ⟨fun k r => ?_, fun r => by simpa using h i r⟩
    apply Dvd.dvd.trans _ (h k r)
    apply pow_dvd_pow
    apply Nat.mul_le_mul_left
    rw [List.count_cons]
    omega
  · rintro ⟨h,h'⟩ k r
    by_cases hki : i = k
    · subst k
      simpa using h' r
    · rw [List.count_cons_of_ne hki]
      exact h k r

structure KernelBasis : Prop where
  determinant : T.det = markers P L
  factor (i : Slot p E) : ∃ M : Pairing P.R, D i * T = raise P i (L.count i) * M
  span (n : ℕ) (x : Rows n → P.R) :
    layers P D L x ↔ ∃ y : Rows n → P.R, x = rho n T *ᵥ y

theorem empty_basis : KernelBasis P D [] 1 where
  determinant := by simp [markers]
  factor i := ⟨D i, by simp [raise, show (![1,1] : Fin 2 → P.R) = (fun _ => 1) from
    funext fun j => by fin_cases j <;> rfl]⟩
  span n x := by simp [layers, rho_one]

theorem det_remaining (hT : T.det = markers P L)
    (i : Slot p E) (M : Pairing P.R) (hM : D i * T = raise P i (L.count i) * M) :
    M.det = (D i).det * others P i L := by
  have reg := isRegular_iff_mem_nonZeroDivisors.mpr (P.eta_regular i)
  apply (reg.pow (L.count i)).left
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, raise_det, hT, markers_split P i L] at hd
  exact hd.symm.trans (mul_left_comm ..)

structure Pivot (i : Slot p E) (M A B : Pairing P.R) : Prop where
  factor : D i * T = raise P i (L.count i) * M
  left : A * B = 1
  right : B * A = 1
  det : A.det = 1
  clear : P.eta i ∣ (M*A) 0 1
  x : P.ev i ((M*A) 0 0) ≠ 0
  y : P.ev i ((M*A) 1 1) ≠ 0

theorem exists_pivot (hT : KernelBasis P D L T) (i : Slot p E)
    (hD : P.ev i (D i).det ≠ 0) :
    ∃ M A B, Pivot P D L T i M A B := by
  obtain ⟨M, hm⟩ := hT.factor i
  obtain ⟨A,B,ab,ba,detA,clear⟩ := pivot_exists P i M
  have ne : P.ev i (M*A).det ≠ 0 := by
    rw [Matrix.det_mul, detA, mul_one, det_remaining P D L T hT.determinant i M hm, map_mul]
    exact mul_ne_zero hD (others_ne P i L)
  rw [det_split P i clear] at ne
  exact ⟨M,A,B,hm,ab,ba,detA,clear,(mul_ne_zero_iff.mp ne).1,(mul_ne_zero_iff.mp ne).2⟩


variable {P D L T} {i : Slot p E} {M A B : Pairing P.R}

theorem Pivot.new_layer (k : Pivot P D L T i M A B) {n : ℕ} (z : Rows n → P.R) :
    (∀ r : Rows n, P.eta i ^ (r.val * (L.count i + 1)) ∣
      (rho n (D i) *ᵥ (rho n (T * A) *ᵥ z)) r) ↔
    ∃ y, z = rho n (raise P i 1) *ᵥ y := by
  have hr := isRegular_iff_mem_nonZeroDivisors.mpr (P.eta_regular i)
  rw [← raise_iff]
  simp only [mulVec_mulVec, ← rho_mul, ← mul_assoc, k.factor]
  rw [mul_assoc]
  exact clear_shifted (P.ev i) (P.ker i) hr k.clear k.x k.y z (L.count i)

theorem Pivot.advance (k : Pivot P D L T i M A B) (hT : KernelBasis P D L T) :
    KernelBasis P D (i :: L) (T * A * raise P i 1) where
  determinant := by
    rw [Matrix.det_mul, Matrix.det_mul, k.det, hT.determinant, raise_det, pow_one, mul_one,
      mul_comm]
    rfl
  factor j := by
    rw [← mul_assoc, ← mul_assoc]
    by_cases h : i = j
    · subst j
      rw [List.count_cons_self, k.factor, mul_assoc (raise P _ _)]
      exact raise_mul _ _ _ _ k.clear
    · obtain ⟨N,hN⟩ := hT.factor j
      rw [List.count_cons_of_ne h, hN, mul_assoc (raise P _ _), mul_assoc (raise P _ _)]
      exact ⟨_,rfl⟩
  span n x := by
    rw [layers_cons, hT.span]
    constructor
    · rintro ⟨⟨y,rfl⟩, hy⟩
      let z := rho n B *ᵥ y
      have hz : rho n T *ᵥ y = rho n (T * A) *ᵥ z := by
        unfold z
        simp only [rho_mul, mulVec_mulVec, mul_assoc, rho_inv n k.left, mul_one]
      rw [hz] at hy ⊢
      obtain ⟨c,hc⟩ := (k.new_layer z).mp hy
      exact ⟨c, by rw [hc, mulVec_mulVec, ← rho_mul]⟩
    · rintro ⟨y,rfl⟩
      rw [rho_mul, ← mulVec_mulVec]
      exact ⟨⟨_, by rw [rho_mul, ← mulVec_mulVec]⟩, (k.new_layer _).mpr ⟨y,rfl⟩⟩

theorem kernel_exists (P : Prism p E) (D : Slot p E → Pairing P.R)
    (hD : ∀ i, P.ev i (D i).det ≠ 0) (L : List (Slot p E)) :
    ∃ T, KernelBasis P D L T := by
  induction L with
  | nil => exact ⟨1, empty_basis P D⟩
  | cons i L ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨M,A,B,k⟩ := exists_pivot P D L T hT i (hD i)
    exact ⟨_, k.advance hT⟩

#print axioms kernel_exists
end ErdosWoods.Comparison.Orders.Symmetric
