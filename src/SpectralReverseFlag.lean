import SpectralPivotAssignment

/-!
# Assign the leading rows of a nonsingular block to the reversed coordinate flag
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

omit [LinearOrder R] in
theorem short_exists (M : Matrix R R (𝓞 E)) :
    ∃ t : ℝ, 0 ≤ t ∧ Short M (exp t) := by
  obtain ⟨C,hC⟩ := Finite.exists_le (fun a : (E →+* ℂ) × R × R => ‖a.1 (M a.2.1 a.2.2:E)‖)
  refine ⟨max C 0,le_max_right _ _,fun σ i j => ?_⟩
  exact (hC (σ,i,j)).trans ((le_max_left C 0).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem assign (M : Matrix R R (𝓞 E)) (h : M.det ≠ 0) (q : R → ℕ) :
    ∃ (p : R ≃ R) (D : Matrix R R (𝓞 E)),
    (∀ i k, q k < q (p i) → D i k = 0) ∧
    (∀ i, (D*M) i i ≠ 0) ∧ (∀ i k, i < k → (D*M) i k = 0) := by
  obtain ⟨t,ht,hm⟩ := short_exists M.adjugate
  have hn : M.adjugate.det ≠ 0 := by rw [det_adjugate];exact pow_ne_zero _ h
  obtain ⟨C,hc⟩ := sweep_exists hn ht hm q univ
  obtain ⟨p,hp⟩ := hc.permutation
  refine ⟨p,C*M.adjugate,fun i => (hp i).2.1,?_⟩
  rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,mul_one]
  exact ⟨fun i => mul_ne_zero h (hc.diag i),fun i k hik => by simp [hc.lower hik]⟩

variable {n : ℕ}
theorem reversed (B : Matrix (Fin n) (Fin n) (𝓞 E)) (h : B.det ≠ 0) (q : Fin n → ℕ) :
    ∃ (p : Equiv.Perm (Fin n)) (D : Matrix (Fin n) (Fin n) (𝓞 E)),
    (∀ i k, q k < q (p i) → D i k = 0) ∧
    (∀ i, (D*B) i i ≠ 0) ∧ (∀ i k, k < i → (D*B) i k = 0) := by
  let e : Equiv.Perm (Fin n) := Fin.revPerm
  let A := B.submatrix e e
  obtain ⟨p,D,hp,hd,hl⟩ := assign A (by rw [det_submatrix_equiv_self];exact h) (q ∘ e)
  have he : D.submatrix e e * B = (D*A).submatrix e e := by
    rw [← submatrix_mul_equiv _ _ _ e _]
    have hA : A.submatrix e e = B := by
      apply Matrix.ext
      intro i j
      change B i.rev.rev j.rev.rev = B i j
      simp
    rw [hA]
  refine ⟨(e.trans p).trans e,D.submatrix e e,fun i k hh => hp (e i) (e k) ?_,?_⟩
  · change q (k.rev.rev) < _
    rw [Fin.rev_rev]
    exact hh
  rw [he]
  exact ⟨fun i => hd _,fun i k hik => hl _ _ (Fin.rev_lt_rev.mpr hik)⟩

#print axioms reversed

end ErdosWoods.Comparison.Orders.Metric
