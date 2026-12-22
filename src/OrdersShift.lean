import OrdersHistory

/-!
# Adding arbitrary scalar offsets to all symmetric powers

Use adjugates to remove an invertible pair on every chart. This avoids
a determinant formula in the higher-dimensional symmetric power, and
does not assume that the prism is a domain.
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

theorem cancel_power (i : Slot p E) (a b : ℕ) (x : P.R) :
    P.eta i ^ (a+b) ∣ P.eta i ^ a * x ↔ P.eta i ^ b ∣ x := by
  rw [pow_add]
  constructor
  · rintro ⟨c,hc⟩
    rw [mul_assoc] at hc
    have r := isRegular_iff_mem_nonZeroDivisors.mpr (P.eta_regular i)
    exact ⟨c, (r.pow a).left hc⟩
  · exact fun h => mul_dvd_mul (dvd_refl _) h

theorem cancel_nonzero (i : Slot p E) {a : P.R} (ha : P.ev i a ≠ 0)
    (k : ℕ) (x : P.R) (h : P.eta i ^ k ∣ a * x) : P.eta i ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have d : P.eta i ∣ a*x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have hd := (P.eta_prime i).dvd_or_dvd d
    obtain ⟨x,rfl⟩ := hd.resolve_left (fun hh => ha ((P.ker ..).mpr hh))
    have hx : P.eta i ^ k ∣ a*x := by
      rw [← cancel_power P i 1 k, pow_one, mul_left_comm]
      rwa [Nat.add_comm]
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih x hx)

theorem all_iff (x : P.R) :
    (∀ i, P.eta i ^ H.count i ∣ x) ↔ markers P H ∣ x := by
  constructor
  · induction H generalizing x with
    | nil => simp [markers]
    | cons i H ih =>
      intro h
      have dhi := h i
      rw [List.count_cons_self] at dhi
      obtain ⟨y,rfl⟩ := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) dhi
      change P.eta i * markers P H ∣ _
      refine mul_dvd_mul (dvd_refl _) (ih _ fun j => ?_)
      by_cases he : i = j
      · subst j
        rw [← cancel_power P i 1, pow_one]
        rwa [Nat.add_comm]
      · apply cancel_nonzero P j (P.ev_eta_ne (Ne.symm he))
        simpa [List.count_cons_of_ne he] using h j
  · exact fun h i => dvd_trans (by rw [markers_split P i]; exact dvd_mul_right _ _) h

theorem rho_adj (n : ℕ) (M : Pairing P.R) (x : Rows n → P.R) (l : Rows n) :
    (rho n M.adjugate *ᵥ (rho n M *ᵥ x)) l = M.det ^ n * x l := by
  rw [mulVec_mulVec, ← rho_mul, Matrix.adjugate_mul, Matrix.smul_one_eq_diagonal,
    rho_diag, Matrix.mulVec_diagonal, ← pow_add, Nat.add_sub_of_le (by omega : l.val ≤ n)]

theorem chart_cancel (i : Slot p E) {n : ℕ} (M : Pairing P.R) (hM : P.ev i M.det ≠ 0)
    (k : ℕ) (x : Rows n → P.R) :
    (∀ l, P.eta i ^ k ∣ (rho n M *ᵥ x) l) ↔ ∀ l, P.eta i ^ k ∣ x l := by
  constructor
  · intro h l
    apply cancel_nonzero P i (a := M.det ^ n) (by rw [map_pow]; exact pow_ne_zero _ hM)
    rw [← rho_adj P n M x l]
    rw [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    exact fun j _ => (h j).mul_left _
  · intro h l
    rw [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    exact fun j _ => (h j).mul_left _

def shifted {n : ℕ} (x : Rows n → P.R) :=
  ∀ i (l : Rows n), P.eta i ^ (l.val * L.count i + H.count i) ∣
    (rho n (D i) *ᵥ x) l

theorem shifted_on (hT : KernelBasis P D L T)
    (hD : ∀ i, P.ev i (D i).det ≠ 0) {n : ℕ} (x : Rows n → P.R) :
    shifted P D L H (rho n T *ᵥ x) ↔ ∀ l, markers P H ∣ x l := by
  have hs : (∀ l, markers P H ∣ x l) ↔ ∀ i l, P.eta i ^ H.count i ∣ x l := by
    simp_rw [← all_iff P H]
    exact forall_comm
  rw [hs]
  apply forall_congr'
  intro i
  obtain ⟨M,hm⟩ := hT.factor i
  have he : P.ev i M.det ≠ 0 := by
    rw [det_remaining P D L T hT.determinant i M hm, map_mul]
    exact mul_ne_zero (hD i) (others_ne P i L)
  rw [← chart_cancel P i M he]
  apply forall_congr'
  intro l
  rw [mulVec_mulVec, ← rho_mul, hm, rho_mul, ← mulVec_mulVec, raise,
      rho_diag, Matrix.mulVec_diagonal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      ← pow_mul]
  rw [Nat.mul_comm (L.count i), cancel_power]

theorem shifted_basis (hT : KernelBasis P D L T) (hD : ∀ i, P.ev i (D i).det ≠ 0)
    (n : ℕ) (x : Rows n → P.R) :
    shifted P D L H x ↔ ∃ y, x = rho n T *ᵥ (markers P H • y) := by
  constructor
  · intro h
    have h₀ : layers P D L x := fun i l =>
      dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (h i l)
    obtain ⟨z,rfl⟩ := (hT.span n x).mp h₀
    choose y hy using (shifted_on P D L T H hT hD z).mp h
    exact ⟨y, by rw [show z = markers P H • y from funext hy]⟩
  · rintro ⟨z,rfl⟩
    exact (shifted_on P D L T H hT hD _).mpr fun l => dvd_mul_right _ (z l)

#print axioms shifted_basis
end ErdosWoods.Comparison.Orders.Symmetric
