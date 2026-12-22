import OrdersSweepBracket

/-! # Clipping tensor tests with a common starting depth -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ l, Fintype (R l)] [∀ l, Nonempty (R l)]
    {d : ∀ l, R l → ℝ} {p : ∀ l, R l → Finset (R l)}
    {a : (∀ l, R l) → ℝ} {f : ((∀ l, R l) → ℝ) → ℝ}
    {T ε δ B V L t H D : ℝ}

def profile (D : ℝ) (d : ∀ l, R l → ℝ) (x : ∀ l, R l) := D + depth d x

omit [∀ l, Nonempty (R l)] in
theorem profile_valid (h : ∀ l i, 0 ≤ d l i ∧ d l i ≤ H)
    (hp : ∀ l i j, j ∈ p l i → d l i ≤ d l j)
    (hd : 0 ≤ D) (ht : D + Fintype.card Λ * H ≤ T) :
    valid (past p) T (profile D d) := by
  constructor
  · intro x
    refine ⟨add_nonneg hd (sum_nonneg fun l _ => (h l _).1),le_trans ?_ ht⟩
    have ha := sum_le_sum (s:=univ) fun l _ => (h l (x l)).2
    rw [sum_const,card_univ,nsmul_eq_mul] at ha
    exact add_le_add le_rfl ha
  · exact fun i j hj => add_le_add le_rfl (higher hp i j hj)

def spread (n : ℕ) (H t B V L ε : ℝ) :=
  let δ := smallTail n H t B
  ε + (B+δ)*L + δ*V

/-- Two sweeps, one started uniformly and the other ending uniformly. -/
theorem discrepancy_bound (F : Accurate (past p) T ε V L f a)
    (h : ∀ l i, 0 ≤ d l i ∧ d l i ≤ H)
    (hp : ∀ l i j, j ∈ p l i → d l i ≤ d l j)
    (hd : 0 ≤ D) (hT : D + Fintype.card Λ * H ≤ T)
    (ht : 0 < t) (hs : t * H ≤ 1) (hB : 0 ≤ B) :
    |discrepancy f a (profile D d)| ≤ spread (Fintype.card Λ) H t B V L ε := by
  obtain ⟨h₁,h₂⟩ := tails h ht hs B
  have hx := profile_valid h hp hd hT
  refine abs_le.mpr ⟨F.from_above hx hB ?_,F.from_below hx hB ?_⟩
  · simpa only [profile,expect_add_distrib,expect_const univ_nonempty,
      add_sub_add_left_eq_sub] using h₁
  · simpa only [profile,expect_add_distrib,expect_const univ_nonempty,
      add_sub_add_left_eq_sub] using h₂

#print axioms discrepancy_bound
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
