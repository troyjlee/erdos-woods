import Three.Volume.Window
import P.M48219

/-!
# Truncating a local inverse on several coordinate sets

Translate the multiplier to the point of evaluation and discard terms above
a selected degree. Translation back preserves every nonnegative weighted
degree bound already imposed. The discarded terms still vanish to the
selected order after multiplication by any polynomial.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961 MvPolynomial
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443)
open w357961.w560388.w846893
open private w294515 from P.M48219
open private w816255 from P.M77216

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

/-- Each extra atom allows a remainder of high order along its set of axes. -/
def jets (z : ι → ℤ) (r e : ℝ) : List (Finset ι × ℝ) → w689164 (w667447 ι (ι → ℤ))
  | [] => .atom (.t z Finset.univ (r*e))
  | d :: ds => .atom (.t z d.1 (d.2*e)) ⊓ jets z r e ds

omit [Fintype ι] in
private theorem indicator_nonneg (T : Finset ι) : ∀ i, 0 ≤ w502878 T i :=
  fun i => by simp only [w502878]; split <;> norm_num

private theorem truncate (y : w300491 p ι (w646443 p)) (H Q : v129527 (w646443 p) dep)
    (T : Finset ι) (x : ℝ) :
    ∃ J ∈ w271546 p dep (w646443 p) (w502878 T) x,
      (∀ (ω : ι → ℝ), (∀ i, 0 ≤ ω i) → ∀ a, H ∈ w240864 p dep (w646443 p) ω a →
        J ∈ w240864 p dep (w646443 p) ω a) ∧
      Q * H - Q * J ∈ w084218 dep (w646443 p) y (w502878 T) x := by
  classical
  let B := v159054 dep (w646443 p) y H
  let test := fun a : v174850 dep => v957260 p (w502878 T) a ≤ x
  let J := ∑ a ∈ B.support.filter test, monomial a (B.coeff a)
  let D := ∑ a ∈ B.support.filter (fun a => ¬test a), monomial a (B.coeff a)
  have split : J + D = B := by
    unfold J D
    rw [Finset.sum_filter_add_sum_filter_not]
    exact B.as_sum.symm
  have tiny : J ∈ w271546 p dep (w646443 p) (w502878 T) x := by
    refine Submodule.sum_mem _ fun a ha => w606670.2 fun b hb => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact (Finset.mem_filter.1 ha).2
  have high : D ∈ w518310 p dep (w646443 p) (w502878 T) x := by
    refine Submodule.sum_mem _ fun a ha => w230301.2 fun b hb => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact not_le.1 (Finset.mem_filter.1 ha).2
  refine ⟨v159054 dep (w646443 p) (-y) J,?_,?_,?_⟩
  · refine w606670.2 fun a ha => le_of_forall_pos_lt_add fun δ hδ => ?_
    exact w516864.1 (w987774 (indicator_nonneg T) (-y)
      (w816255 (lt_add_of_pos_right _ hδ) tiny)) a ha
  · intro ω hw a ha
    refine w987774 hw (-y) (Submodule.sum_mem _ fun b hb => w516864.2 fun c hc => ?_)
    rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
    exact w516864.1 (w987774 hw y ha) b (Finset.mem_filter.1 hb).1
  · refine Submodule.mem_comap.2 ?_
    rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, w294515, ← mul_sub,
      show v159054 dep (w646443 p) y H - J = D by rw [← show J+D = v159054 dep (w646443 p) y H from split,add_sub_cancel_left], mul_comm]
    have lo : v159054 dep (w646443 p) y Q ∈ w360719 p dep (w646443 p) (w502878 T) 0 :=
      w910113.2 fun a _ => w073840 (indicator_nonneg T) a
    simpa only [add_zero] using w545178 high lo

/-- Impose the subset bounds one at a time on the ordinary local inverse.
Only the final product needs to satisfy the weighted test. -/
theorem inverse_jets (z : ι → ℤ) (Q G : v129527 (w646443 p) dep)
    {e N r : ℝ} (he : 0 < e) (he' : e ≤ 1/30000) (hN : 0 < N) (hr : r ≤ 2)
    (hQ : ev (w646443 p) dep (w664217 p (w646443 p) z) Q ≠ 0)
    (hG : G ∈ w722469 p dep (w646443 p) ((1-e)*N))
    (hprod : ∀ H ∈ w240864 p dep (w646443 p) 1 ((r+1/10000)*e*((1-e)*N)),
      Q * H ∈ w722469 p dep (w646443 p) ((1-e)*N))
    (cuts : List (Finset ι × ℝ)) (hcuts : ∀ d ∈ cuts, d.2 ≤ 2) :
    ∃ H ∈ w240864 p dep (w646443 p) 1 ((r+1/10000)*e*((1-e)*N)),
      (∀ d ∈ cuts, H ∈ w240864 p dep (w646443 p) (w502878 d.1) ((d.2+1/10000)*e*((1-e)*N))) ∧
      G - Q * H ∈ w451021 p dep N ((1-e)*N) (jets z r e cuts) := by
  have space (x : ℝ) (hx : x ≤ 2) : x*e*N < (x+1/10000)*e*((1-e)*N) := by
    linarith only [mul_pos (mul_pos he hN) (show 0 < 1 - 20001 * e by linarith),
      mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg e) hN.le)]
  induction cuts with
  | nil =>
    obtain ⟨H,hH,hGH⟩ := w965133 p ι dep z Q G (r*e*N) hQ
    have ord := w816255 (space r hr) hH
    exact ⟨H,ord,by simp, hGH,Submodule.sub_mem _ hG (hprod _ ord)⟩
  | cons d ds ih =>
    obtain ⟨H,hH,hds,hGH⟩ := ih fun c hc => hcuts c (List.mem_cons_of_mem _ hc)
    obtain ⟨J,hJ,preserve,high⟩ := truncate (w664217 p (w646443 p) z) H Q d.1 (d.2*e*N)
    have ord := preserve 1 (fun _ => zero_le_one) _ hH
    refine ⟨J,ord,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl|hc
      · exact w816255 (space _ (hcuts _ (List.mem_cons_self ..))) hJ
      · exact preserve _ (indicator_nonneg c.1) _ (hds c hc)
    · rw [show G - Q * J = (Q * H - Q * J) + (G - Q * H) by ring]
      exact Submodule.add_mem_sup ⟨high,Submodule.sub_mem _ (hprod _ hH) (hprod _ ord)⟩ hGH

end ErdosWoods.Three.Volume
