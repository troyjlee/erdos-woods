import Three.Rule.Slack

/-! # Uniform integral height of the small points -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Compact (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


variable {A : ℝ}

open Bridge.Fibre

private theorem abs_tail {w : Slot → ℕ} {x : Slot → ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, w i ≤ 35) (hx : ∀ i, |x i| ≤ A) :
    |∏ i ∈ tail, x i ^ w i| ≤ A^35 := by
  rw [Finset.abs_prod]
  have ht := (Finset.sum_le_sum_of_subset (Finset.subset_univ tail) (f:=w)).trans hw
  refine le_trans ?_ (pow_le_pow_right₀ ha ht)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

private theorem bound {w : Slot → ℕ} {u : Fin 7 → ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, w i ≤ 35) (hw₀ : w 0 = 1) (h : ∀ i, |u i| ≤ A)
    (hs : 1 ≤ |S₀ u|) (s₀ : |S₀ u| ≤ A) (v₀ : |V u| ≤ A)
    (hx : ∀ i, |base u i| ≤ A) (i : Axis) : |site w u i| ≤ 4*A^111 := by
  have h₀ : 0 ≤ A := by linarith
  have b : |B w u| ≤ A^35 := abs_tail ha hw hx
  have d : |W w u| ≤ A^35 := abs_tail ha
    ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => Nat.sub_le (w i) 1).trans hw) hx
  have c : A ≤ A^111 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 111)
  have c' : A ≤ 4*A^111 := by linarith only [c,ha]
  have p35 := pow_le_pow_right₀ ha (by decide : 35 ≤ 111)
  have p36 := pow_le_pow_right₀ ha (by decide : 36 ≤ 111)
  have y₀ : |Y w u| ≤ A^36 := by
    rw [Y,abs_mul,pow_succ A 35]
    exact mul_le_mul b (h 0) (abs_nonneg _) (by positivity)
  cases i with
  | x j =>
    change |coord w u j| ≤ _
    unfold coord
    split
    · have y₂ : |Y w u ^ 2| ≤ A^110 := by
        rw [abs_pow]
        refine (pow_le_pow_left₀ (abs_nonneg _) y₀ _).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ ha (by decide)
      have diff : |Y w u ^ 2 - S₀ u ^ 110| ≤ 2*A^110 := by
        have z := abs_sub (Y w u ^ 2) (S₀ u ^ 110)
        rw [abs_pow (S₀ u)] at z
        linarith only [z,y₂,pow_le_pow_left₀ (abs_nonneg _) s₀ 110]
      rw [X₀,abs_mul]
      refine (mul_le_mul (h 0) diff (abs_nonneg _) h₀).trans ?_
      rw [pow_succ A 110]
      linarith only [mul_nonneg (pow_nonneg h₀ 110) h₀]
    exact (hx _).trans c'
  | s => exact s₀.trans c'
  | y => exact y₀.trans (by linarith only [p36,c,ha])
  | T =>
    change |T w u| ≤ _
    refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n:=6) hs)).trans ?_
    rw [← abs_pow,← abs_mul,eq_sub_of_add_eq (unit w u)]
    have z := abs_sub 1 (W w u * V u)
    have d' := mul_le_mul d v₀ (abs_nonneg _) (by positivity)
    rw [← abs_mul,← pow_succ] at d'
    change |W w u * V u| ≤ A^36 at d'
    rw [abs_one] at z
    linarith only [z,d',p36,c,ha]
  | V => exact v₀.trans c'
  | W =>
    rw [site,assemble,power w hw₀]
    linarith only [d,p35,c,ha]

def edge : ℝ := 2*((G₀:ℝ)+1)^7

theorem edge_range : 1 ≤ edge ∧ edge ≤ 2^450 := by
  unfold edge
  constructor
  · exact_mod_cast (show 1 ≤ 2*(G₀+1)^7 by decide +kernel)
  · exact_mod_cast (show 2*(G₀+1)^7 ≤ 2^450 by decide +kernel)

theorem site_bound (a : Data N) (j : Box) (i : Axis) :
    |(smallSite a j i:ℝ)| ≤ 4*edge^111 := by
  let u := Int.castRingHom ℝ ∘ sample j
  let g : ℝ := G₀
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have h (k : Fin 7) : |u k| ≤ g := by
    simp only [u,g,Function.comp_apply,Int.coe_castRingHom,sample,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact_mod_cast (Nat.le_of_lt_succ (j k).isLt).trans (edge_le k)
  have hs : |S₀ u| ≤ g+1 := by
    unfold S₀
    linarith only [abs_add_le 1 (u 5),abs_one (α:=ℝ),h 5]
  have lg : 1 ≤ g+1 := by linarith only [hg]
  have key (k : Fin 7) : |1 + S₀ u ^ 6 * u k| ≤ edge := by
    have hprod := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 6)
      ((h k).trans (by linarith : g ≤ g+1)) (abs_nonneg _) (by positivity)
    rw [← abs_pow,← abs_mul,← pow_succ] at hprod
    change _ ≤ 2*(g+1)^7
    norm_num1 at hprod
    linarith only [one_le_pow₀ (n:=7) lg,hprod,abs_add_le 1 (S₀ u ^ 6 * u k),abs_one (α:=ℝ)]
  have step : g+1 ≤ edge := by
    change _ ≤ 2*(g+1)^7
    linarith only [le_self_pow₀ lg (show 7 ≠ 0 by decide), one_le_pow₀ (n:=7) lg]
  rw [smallSite,identify_graph]
  change |Int.castRingHom ℝ (site _ _ _)| ≤ _
  rw [site_map]
  refine bound edge_range.1 (Compact.valid a.row).2.2 (Compact.valid a.row).1
    (fun k => (h k).trans (by linarith only [step])) ?_ (hs.trans step)
    (key 6) (fun k => key (k.castAdd 2)) i
  exact (show 1 ≤ S₀ u by simp [S₀,u,sample]).trans (le_abs_self _)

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
