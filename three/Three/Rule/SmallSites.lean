import Three.Rule.Slack

/-! # Uniform integral height of the small points -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open Blocks (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


variable {A : ℝ}

theorem abs_monomial {w : Slot → ℕ} {x : Slot → ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, w i ≤ 35) (hx : ∀ i, |x i| ≤ A) : |Blocks.monomial w x| ≤ A^35 := by
  rw [Blocks.monomial,Finset.abs_prod]
  refine le_trans ?_ (pow_le_pow_right₀ ha hw)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _)

private theorem mul_bound {x y : ℝ} {n : ℕ} (ha : 1 ≤ A)
    (hx : |x| ≤ A^n) (hy : |y| ≤ A) (hn : n ≤ 110) : |x*y| ≤ A^111 := by
  rw [abs_mul,show 111 = 110+1 by rfl,pow_succ]
  exact mul_le_mul (hx.trans (pow_le_pow_right₀ ha hn)) hy (abs_nonneg _) (pow_nonneg (by linarith) _)

private theorem three {x y z B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
    |x-y-z| ≤ 4*B := by
  linarith only [hx,hy,hz,abs_nonneg x,abs_sub x y,abs_sub (x-y) z]

theorem assemble_small {w : Slot → ℕ} {x : Slot → ℝ} {s y T V : ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, w i ≤ 35) (hx : ∀ i, |x i| ≤ A)
    (s₀ : |s| ≤ A) (y₀ : |y| ≤ A) (t₀ : |T| ≤ A) (v₀ : |V| ≤ A)
    (i : Axis) : |assemble w x s y T V i| ≤ 4*A^111 := by
  have b : A ≤ A^111 := by
    simpa only [pow_one] using pow_le_pow_right₀ ha (by decide : 1 ≤ 111)
  have c : A ≤ 4*A^111 := by linarith only [b,ha]
  have d := abs_monomial (w:=fun i => w i - 1) ha
    ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => Nat.sub_le (w i) 1).trans hw) hx
  cases i with
  | x i => exact (hx i).trans c
  | s => exact s₀.trans c
  | y => exact y₀.trans c
  | T => exact t₀.trans c
  | V => exact v₀.trans c
  | r =>
    rw [assemble]
    apply three
    · rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) y₀ _).trans (pow_le_pow_right₀ ha (by decide))
    · rw [mul_comm]
      exact mul_bound ha (by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) s₀ _) y₀
        (by decide : 110 ≤ 110)
    exact (abs_monomial ha hw hx).trans (pow_le_pow_right₀ ha (by decide))
  | W =>
    exact d.trans ((pow_le_pow_right₀ ha (by decide : 35 ≤ 111)).trans
      (by linarith only [ha,b]))
  | v =>
    rw [assemble,← sub_neg_eq_add]
    apply three
    · exact mul_bound ha (by rw [pow_one];exact s₀) t₀ (by decide : 1 ≤ 110)
    · rw [abs_neg]
      exact mul_bound ha d v₀ (by decide)
    rw [abs_one]
    exact ha.trans b

def edge : ℝ := (G₀:ℝ)+1

theorem edge_range : 1 ≤ edge ∧ edge ≤ 2^60 := by
  refine ⟨by unfold edge;linarith only [Nat.cast_nonneg (α:=ℝ) G₀],?_⟩
  unfold edge
  exact_mod_cast (show G₀+1 ≤ 2^60 by decide +kernel)

theorem site_bound (a : Data N) (j : Box) (i : Axis) :
    |(smallSite a j i:ℝ)| ≤ 4*edge^111 := by
  have h (u : Fin 10) : |(sample j u:ℝ)| ≤ edge := by
    rw [sample,Int.cast_natCast,abs_of_nonneg (by positivity),edge]
    exact_mod_cast (j u).isLt.le.trans (Nat.add_le_add_right (edge_le u) 1)
  rw [smallSite,identify_graph]
  change |Int.castRingHom ℝ (assemble _ _ _ _ _ _ _)| ≤ _
  rw [assemble_map]
  exact assemble_small edge_range.1 (Blocks.valid a.row).2.2
    (fun u => h (Fin.castAdd 4 u)) (h 6) (h 7) (h 8) (h 9) i

theorem small_cost (a : Data N) (j : Box) (i : Axis) : v023688 (smallSite a j i) ≤ 100000 := by
  have hs : 0 < edge := by linarith only [edge_range.1]
  have he := one_le_pow₀ (n:=111) edge_range.1
  have hlog := log_le_log hs edge_range.2
  rw [log_pow] at hlog
  have m := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have n := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  unfold v023688
  refine (log_le_log (by positivity) (max_le (by linarith only [he]) (site_bound a j i))).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast at *
  linarith only [hlog,m,n]

#print axioms small_cost
end ErdosWoods.Three.Rule
