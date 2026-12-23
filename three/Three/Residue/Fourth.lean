import Three.Residue.Variance

/-!
# A fourth moment bound for a finite orbit average

Each coordinate of the ordered average moves the result by at most
twice the radius divided by the length. The tensor variance estimate
applied to the squared distance upgrades the original second moment
to a fourth moment, reducing the sample size at every projection.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 w080701.Lift
open scoped NNReal BigOperators

private theorem square_difference {x y d : ℝ} (h : |x-y| ≤ d) :
    (x^2 - y^2)^2 ≤ 2 * d^2 * (x^2 + y^2) := by
  have l : (x-y)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have r : (x+y)^2 ≤ 2 * (x^2 + y^2) := by linarith [sq_nonneg (x-y)]
  calc
    _ = (x-y)^2 * (x+y)^2 := by ring
    _ ≤ d^2 * (2 * (x^2 + y^2)) := by gcongr
    _ = _ := by ring

section
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

private theorem sum_lipschitz (u v : ℕ → X) (n : ℕ) :
    dist (w080701.w502595 u n) (w080701.w502595 v n) ≤
      ∑ i ∈ Finset.range n, dist (u i) (v i) := by
  induction n with
  | zero => simp [w080701.w502595]
  | succ n ih =>
    rw [w080701.w502595, w080701.w502595, Finset.sum_range_succ]
    exact (w933315 _ _ _ _).trans (add_le_add_left ih _)

variable [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
  {S : Subgroup w328301} {u : X} {R : ℝ} {N : ℕ}

private theorem change_one (hu : w225675 u ≤ R) (i : Fin N) (x y : Fin N → S)
    (e : ∀ j, j ≠ i → x j = y j) :
    dist (w114542 (w341542 x u) N) (w114542 (w341542 y u) N) ≤ 2 * R / N := by
  rw [w114542,w114542,v039638,NNReal.coe_inv,NNReal.coe_natCast,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((sum_lipschitz _ _ _).trans ?_) (by positivity)
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · have bound (g : w328301) : dist (g • u) 0 ≤ R := by
      rw [← w834850 g,dist_smul]; exact hu
    simp only [w341542, dite_eq_left i.isLt]
    refine (dist_triangle _ 0 _).trans ?_
    rw [dist_comm (0:X), two_mul]
    exact add_le_add (bound _) (bound _)
  · intro j hj ne
    have h := Finset.mem_range.mp hj
    simp only [w341542,dite_eq_left h,e ⟨j,h⟩ (fun eq => ne (congrArg Fin.val eq)),dist_self]

theorem orbit_fourth (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R) (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 4) ≤
      9 * (R ^ 2 / N)^2 := by
  let F := fun θ : Fin N → S => dist (w114542 (w341542 θ u) N) (w123375 S u)
  let c : ℝ := 2 * (2 * R / N)^2
  have v := tensor_variance (fun θ => (F θ)^2) c fun i x y e =>
    square_difference ((abs_dist_sub_le _ _ _).trans (change_one hu i x y e))
  have m : 𝔼 θ, (F θ)^2 ≤ R ^ 2 / N := w791886 S hu hN
  have p : 0 ≤ 𝔼 θ, (F θ)^2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have a : 0 ≤ c := by unfold c; positivity
  calc
    _ = 𝔼 θ, ((F θ)^2)^2 := by simp only [←pow_mul, F]
    _ ≤ _ := v
    _ ≤ (R^2 / N)^2 + N*c*(R^2/N) := by gcongr
    _ = 9*(R^2 / N)^2 := by unfold c; field_simp; ring

end
end ErdosWoods.Three.Residue
