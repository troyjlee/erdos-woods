import Three.Rule.Slack

/-! # Uniform integral height of the small points -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


variable {A : ℝ}

open Bridge.Fibre

private theorem abs_prod {w : Slot → ℕ} {x : Slot → ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, w i ≤ 35) (hx : ∀ i, |x i| ≤ A) :
    |∏ i, x i ^ w i| ≤ A^35 := by
  rw [Finset.abs_prod]
  refine le_trans ?_ (pow_le_pow_right₀ ha hw)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

private theorem fibreDegrees : ∀ k, ∑ i, bp (weight k) i ≤ 35 ∧ ∑ i, wp (weight k) i ≤ 35 := by
  decide +kernel

private theorem bound {w : Slot → ℕ} {u : Fin 6 → ℝ} (ha : 1 ≤ A)
    (hw : ∑ i, bp w i ≤ 35 ∧ ∑ i, wp w i ≤ 35) (h : ∀ i, |u i| ≤ A)
    (hs : 1 ≤ |S₀ u|) (s₀ : |S₀ u| ≤ A) (v₀ : |V w u| ≤ 2*A^62)
    (hx : ∀ i, |base u i| ≤ A) (i : Axis) : |site w u i| ≤ 4*A^114 := by
  have h₀ : 0 ≤ A := by linarith
  have b : |B w u| ≤ A^35 := abs_prod ha hw.1 hx
  have d : |W w u| ≤ A^35 := abs_prod ha hw.2 hx
  have c : A ≤ A^114 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 114)
  have c' : A ≤ 4*A^114 := by linarith only [c,ha]
  have p35 := pow_le_pow_right₀ ha (by decide : 35 ≤ 114)
  have p36 := pow_le_pow_right₀ ha (by decide : 36 ≤ 114)
  have y₀ : |Y w u| ≤ A^36 := by
    rw [Y,abs_mul,pow_succ A 35]
    exact mul_le_mul b (h 0) (abs_nonneg _) (by positivity)
  have hx₀ : |coord w u 0| ≤ 2*A^111 := by
    change |X₀ w u| ≤ _
    have y₂ : |Y w u ^ 2| ≤ A^110 := by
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
  have hx₁ : |coord w u 1| ≤ A^2 := by
    change |base u 0 * base u 2| ≤ _
    rw [abs_mul,sq]
    exact mul_le_mul (hx 0) (hx 2) (abs_nonneg _) h₀
  have hx₂ : |coord w u 2| ≤ A := hx 1
  have aux (m n : ℕ) (x y : ℝ) (hm : m+n ≤ 113) (h₁ : |x| ≤ 2*A^m) (h₂ : |y| ≤ A^n) :
      |base u 2 * (x*y)| ≤ 4*A^114 := by
    have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    rw [← abs_mul,mul_assoc,← pow_add] at hh
    have tt := mul_le_mul (hx 2) hh (abs_nonneg _) h₀
    rw [← abs_mul,mul_left_comm A,← pow_succ'] at tt
    linarith only [tt,pow_le_pow_right₀ ha (show m+n+1 ≤ 114 by omega),c,ha]
  cases i with
  | x j =>
    change |coord w u j| ≤ _
    fin_cases j
    · exact hx₀.trans (by linarith only [pow_le_pow_right₀ ha (by decide : 111 ≤ 114),c,ha])
    · exact hx₁.trans (by linarith only [pow_le_pow_right₀ ha (by decide : 2 ≤ 114),c,ha])
    exact hx₂.trans c'
  | z j =>
    have hz : |coord w u 2| ≤ A^1 := by simpa using hx₂
    fin_cases j
    · exact aux 2 1 _ _ (by decide) (hx₁.trans (by linarith only [sq_nonneg A])) hz
    · exact aux 111 1 _ _ (by decide) hx₀ hz
    exact aux 111 2 _ _ (by decide) hx₀ hx₁
  | s => exact s₀.trans c'
  | y => exact y₀.trans (by linarith only [p36,c,ha])
  | T =>
    change |T w u| ≤ _
    refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n:=10) hs)).trans ?_
    rw [← abs_pow,← abs_mul,eq_sub_of_add_eq (unit w u)]
    have z := abs_sub 1 (W w u * V w u)
    have d' := mul_le_mul d v₀ (abs_nonneg _) (by positivity)
    rw [← abs_mul,mul_left_comm,← pow_add] at d'
    change |W w u * V w u| ≤ 2*A^97 at d'
    rw [abs_one] at z
    linarith only [z,d',pow_le_pow_right₀ ha (by decide : 97 ≤ 114),c,ha]
  | V => exact v₀.trans (by linarith only [pow_le_pow_right₀ ha (by decide : 62 ≤ 114),c,ha])
  | W =>
    change |W w u| ≤ _
    linarith only [d,p35,c,ha]

def edge : ℝ := 2*((G₀:ℝ)+1)^7

theorem edge_range : 1 ≤ edge ∧ edge ≤ 2^450 := by
  unfold edge
  constructor
  · exact_mod_cast (show 1 ≤ 2*(G₀+1)^7 by decide +kernel)
  · exact_mod_cast (show 2*(G₀+1)^7 ≤ 2^450 by decide +kernel)

private theorem jet_bound {s : ℝ} {z : Slot → ℝ} (ha : 2 ≤ A) (hz : ∀ i, |s * z i| ≤ A)
    (n : ℕ) (l : List Slot) : |jet s z n l| ≤ A^(2*(n+l.length)) := by
  have ha' : 1 ≤ A := by linarith only [ha]
  induction n generalizing l with
  | zero => simpa [jet] using one_le_pow₀ (n:=2*l.length) ha'
  | succ n ih =>
    induction l with
    | nil => simpa [jet] using one_le_pow₀ (n:=2*(n+1)) ha'
    | cons i l h =>
      have b := mul_le_mul (hz i) (ih (i::l)) (abs_nonneg _) (by linarith : 0 ≤ A)
      have e : n + (i::l).length = n+1+l.length := by simp; omega
      rw [e,← abs_mul] at b
      rw [jet,show 2*(n+1+(i::l).length) = 2*(n+1+l.length)+2 by simp;omega,pow_add]
      refine (abs_sub _ _).trans ((add_le_add h b).trans ?_)
      rw [← one_add_mul,mul_comm (1+A)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [ha]) (by positivity)

private theorem jet_length (k : Grouped.Row) : (factors (wp (weight k))).length ≤ 22 := by
  have h (l : List Slot) : l.length = (l.map (fun _ => (1:ℕ))).sum := by
    induction l with
    | nil => rfl
    | cons i l h => rw [List.length_cons,List.map_cons,List.sum_cons,add_comm,h]
  rw [h,factors_sum]
  exact (show ∀ m, (∑ i, wp (weight m) i • (1:ℕ)) ≤ 22 by decide +kernel) k

theorem site_bound (a : Data N) (j : Box) (i : Axis) :
    |(smallSite a j i:ℝ)| ≤ 4*edge^114 := by
  let u := Int.castRingHom ℝ ∘ sample j
  let g : ℝ := G₀
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have h (k : Fin 6) : |u k| ≤ g := by
    simp only [u,g,Function.comp_apply,Int.coe_castRingHom,sample,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact_mod_cast (Nat.le_of_lt_succ (j k).isLt).trans (edge_le k)
  have hs : |S₀ u| ≤ g+1 := by
    unfold S₀
    linarith only [abs_add_le 1 (u 4),abs_one (α:=ℝ),h 4]
  have lg : 1 ≤ g+1 := by linarith only [hg]
  have power : (g+1)^2 ≤ (g+1)^7 := pow_le_pow_right₀ lg (by decide)
  have haveprod (k : Fin 6) : |S₀ u * u k| ≤ (g+1)^7 := by
    rw [abs_mul]
    exact (mul_le_mul hs ((h k).trans (by linarith : g ≤ g+1)) (abs_nonneg _) (by linarith only [lg])).trans ((sq _).symm.le.trans power)
  have one := one_le_pow₀ (n:=7) lg
  have step : g+1 ≤ edge := by
    change _ ≤ 2*(g+1)^7
    linarith only [le_self_pow₀ lg (show 7 ≠ 0 by decide), one]
  have key (j : Slot) : |base u j| ≤ edge := by
    change |1 + S₀ u * u (idx j)| ≤ 2*(g+1)^7
    linarith only [one,haveprod (idx j),abs_add_le 1 (S₀ u * u (idx j)),abs_one (α:=ℝ)]
  have last : |V (weight a.row) u| ≤ 2*edge^62 := by
    have hj (j : Slot) : |S₀ u * trim u j| ≤ edge := by
      rw [trim_apply]
      change _ ≤ 2*(g+1)^7
      linarith only [one,haveprod (idx j)]
    have large : 2 ≤ edge := by change _ ≤ 2*(g+1)^7;linarith only [one]
    have left := (jet_bound large hj 9 (factors (wp (weight a.row)))).trans
      (pow_le_pow_right₀ edge_range.1 (show 2*(9+(factors (wp (weight a.row))).length) ≤ 62 by
        have := jet_length a.row;omega))
    have right := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hs.trans step) 10)
      ((h 5).trans (by linarith only [step] : g ≤ edge)) (abs_nonneg _) (by positivity : 0 ≤ edge^10)
    rw [← abs_pow,← abs_mul,← pow_succ] at right
    rw [V,two_mul]
    exact (abs_add_le _ _).trans (add_le_add left
      (right.trans (pow_le_pow_right₀ edge_range.1 (by decide))))
  rw [smallSite,identify_graph]
  change |Int.castRingHom ℝ (site _ _ _)| ≤ _
  rw [site_map]
  refine bound edge_range.1 (fibreDegrees a.row)
    (fun k => (h k).trans (by linarith only [step])) ?_ (hs.trans step)
    last key i
  exact (show 1 ≤ S₀ u by simp [S₀,u,sample]).trans (le_abs_self _)

theorem small_cost (a : Data N) (j : Box) (i : Axis) : v023688 (smallSite a j i) ≤ 100000 := by
  have hs : 0 < edge := by linarith only [edge_range.1]
  have he := one_le_pow₀ (n:=114) edge_range.1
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
