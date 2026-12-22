import SelectedNullUniform

/-!
# Simultaneous smallness for the finite alphabet

The truncation is fixed independently of the symmetric degree. After
truncation the leaf coefficients and the test may vary within their
respective bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}


theorem Book.modes_bound {q : B.Label → ℝ} {R : ℝ} (hq : ∀ l, |q l| ≤ R)
    (D : ℕ) (k : Mode) (n : ℕ) :
    |B.modes D q k n| ≤ Fintype.card B.Label * R := by
  have h (l : B.Label) : |project (B.tile l).value D k n| ≤ 1 := by
    have hp : 0 ≤ (n:ℝ) / D := by positivity
    unfold project
    rcases (B.tile l).bit true hp with h₁|h₁ <;>
      rcases (B.tile l).bit false hp with h₂|h₂ <;>
        cases k <;> norm_num [h₁,h₂,Mode.sign]
  rw [Book.modes,B.recipe_project]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun l _ => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg (q l)) (h l)).trans (hq l) :
      ∀ l ∈ (univ : Finset B.Label), |q l * project (B.tile l).value D k n| ≤ R)

namespace Plan
variable (p : Plan B D H) {ε : ℝ}
include p

theorem cross_small (k : Mode) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, 0 ≤ R → ∀ q : B.Label → ℝ, (∀ l, |q l| ≤ R) →
      ∀ g : ℕ → ℝ, g 0 = 0 → g (D*H*N) = 0 →
        ∀ C : ℝ, (∀ n, |g n| ≤ C) →
          |cross k (D*H*N) (B.modes D q k) g| ≤ R*C*ε := by
  let M := (Fintype.card B.Label:ℝ)
  have hM : 0 ≤ M := by unfold M;positivity
  let δ := ε/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hv := eventually_all.mpr (fun l => (p.cancels l k).homogeneous hd)
  filter_upwards [hv] with N hN R hR q hq g h0 h1 C hc
  have hC := (abs_nonneg _).trans (hc 0)
  rw [Book.modes,B.recipe_project,cross_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _l : B.Label, R*(C*δ) := by
      refine sum_le_sum fun l _ => ?_
      rw [cross_smul,abs_mul]
      exact mul_le_mul (hq l) (hN l g h0 h1 C hc) (abs_nonneg _) hR
    _ = M*(R*(C*δ)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (M+1)*(R*(C*δ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = R*C*ε := by unfold δ;field_simp

theorem tiny (k : Mode) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, 0 ≤ R → ∀ q : B.Label → ℝ, (∀ l, |q l| ≤ R) →
      |energy k (D*H*N) (B.modes D q k)| ≤ R^2*ε := by
  let M := (Fintype.card B.Label:ℝ)
  have hM : 0 ≤ M := by unfold M;positivity
  filter_upwards [p.cross_small k (show 0 < ε/(M+1) by positivity)] with N hN R hR q hq
  have h := p.recipe q k
  have hu := hN R hR q hq (B.modes D q k) h.starts (h.ends N) _ (Book.modes_bound hq D k)
  rw [cross_self,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  have heq : R*(M*R)*(ε/(M+1)) ≤ R^2*ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < M+1)]
    nlinarith [show 0 ≤ R^2*ε by positivity]
  change 2 * |energy k (D*H*N) (B.modes D q k)| ≤ R*(M*R)*(ε/(M+1)) at hu
  linarith [abs_nonneg (energy k (D*H*N) (B.modes D q k))]

end Plan
#print axioms Plan.tiny
end ErdosWoods.Comparison.Orders.Null
