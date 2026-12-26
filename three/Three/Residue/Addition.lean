import Three.Residue.Primes

/-!
# A rounded sum with logarithmic overhead

The local box estimate includes a logarithm. Keeping it in the
M89781 calculation instead of bounding it by its argument leaves
room for all samples of the projection. The centering and reduction
arguments are those of Project 11, M90324.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory

def width [v080436] (s : Sc) : ℝ := s.lam * v594492 s ^ 22 * spread s
def charge [v080436] (s : Sc) : ℝ := s.lam * v594492 s ^ 22 * tariff s
def fee [v080436] (s : Sc) (W : ℝ) := W * friction s
def radius (s : Sc) : ℝ := 10 * s.w109547 6

variable {A : v746865} {d : v622112 A} {C : ℝ}
private theorem pair (hA : w339979 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.w152852 (y' ⊞₂ z') ∧ w032032 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * Real.log (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.w420401 P y') (A.w420401 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', w971534, my, w157196, ny, -⟩ := hy.v189190 hA hδ le_rfl
  obtain ⟨z', w001209, w646542, w094225, nz, -⟩ := hz.v189190 hA hδ le_rfl
  have w008352 : w510657 y' δ S := ⟨my.1, my.2.mono hR⟩
  have w199074 : w510657 z' δ S := ⟨w646542.1, w646542.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.v827238 (w280452 A)]
  have w209012 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS w971534 w001209 w008352 w199074
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.v345744 P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * Real.log (2 * S / δ) := fun T => by
    have := (d.w729384 hδ w971534 w001209 w008352 w199074).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y' z')
    simp only [v622112.w354763] at box
    simp only [mul_comm (A.v345744 _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.v345744 P y' z', ny, nz, w971534.box w001209, (my.2.box w646542.2).mono (by linarith),
    by simpa using part ∅, fun P => v746865.w643934 P y' z',
    fun T => by linarith [part T, d.w285291 (w971534.box w001209)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.w462413 hδ w971534 w001209 w008352 w199074 P
  refine ⟨gp, ?_⟩
  rw [v758105, v758105, v746865.w466093, v746865.w466093]
  linarith



namespace Window

variable [v080436] {s : Sc} (h : Window s)
include h

theorem width_floor22 : s.lam * v594492 s ^ 22 ≤ width s :=
  le_mul_of_one_le_right (mul_nonneg h.positive.le (pow_nonneg h.pos.le _)) h.spread_one

theorem wide : s.lam ≤ width s :=
  (le_mul_of_one_le_right h.positive.le (one_le_pow₀ h.one)).trans h.width_floor22

theorem width23 : width s ≤ s.lam * v594492 s ^ 23 :=
  (mul_le_mul_of_nonneg_left h.spread_small
    (mul_nonneg h.positive.le (pow_nonneg h.pos.le 22))).trans_eq (by ring)

theorem cover : 32 * width s ≤ s.lam ^ 2 := by
  refine (mul_le_mul_of_nonneg_left h.width23 (by norm_num : (0:ℝ)≤32)).trans ?_
  rw [mul_left_comm, sq]
  exact mul_le_mul_of_nonneg_left (h.absorb (by linarith only [h.big]) (by decide)) h.positive.le

theorem fee_le {W : ℝ} (hi : W ≤ width s) : fee s W ≤ charge s :=
  (mul_le_mul_of_nonneg_right hi h.friction_pos.le).trans_eq (by unfold width charge tariff; ring)

theorem payment {W : ℝ} (lo : 2 ≤ W) (hi : W ≤ width s) : 2000 * (4 * W) * Real.log (2 * (4 * W) / s.w109547 6) ≤
    fee s W := by
  have wl : 0 < W := by linarith only [lo]
  have lp := h.positive
  have pos := h.tiny 6
  have cmp : 2 * (4 * W) / s.w109547 6 ≤ s.lam ^ 8 := by
    rw [Sc.w109547, inv_pow, div_inv_eq_mul, show 8 = 2+6 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.cover, wl, hi]) (by positivity)
  have log := Real.log_le_log (by positivity) cmp
  rw [Real.log_pow] at log
  norm_num at log
  have sJ := Real.log_le_log lp h.lJ
  have c : 64000 * Real.log s.J ≤ friction s := by
    calc
      _ ≤ 2 * 10^76 * cycles s := by unfold cycles; linarith only [Real.log_nonneg (h.one.trans h.size.tJ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ h.cycle_one (by decide)) (by norm_num)
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left log wl.le, mul_le_mul_of_nonneg_left sJ wl.le,
    mul_le_mul_of_nonneg_left c wl.le]

theorem charge_height : charge s ≤ s.lam * v594492 s^23 := by
  calc
    _ ≤ s.lam * v594492 s^22 * v594492 s := mul_le_mul_of_nonneg_left h.tariff_small
          (mul_nonneg h.positive.le (pow_nonneg h.pos.le _))
    _ = _ := by ring

theorem charge_le : charge s ≤ s.J := by
  refine h.charge_height.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h.room (show 23 ≤ 50 by decide)) h.positive.le) ?_
  rw [←sq]
  exact h.power (by decide)

theorem radius_pos : 0 < radius s := by
  exact mul_pos (by norm_num) (h.tiny 6)

theorem radius_bound : radius s ≤ s.w109547 5 := h.step (by linarith only [h.tl,h.big]) _

variable (hA : d.w339979 2000)
include hA

theorem roundedAt {W : ℝ} (lo : 2 ≤ W) (hi : W ≤ width s) {y z : A.M.F} {R R' B B' : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hR : R ≤ 2 * W) (hR' : R' ≤ 2 * W)
    (hB : B ≤ 3 * s.J ^ 2) (hB' : B' ≤ 3 * s.J ^ 2) :
    ∃ w, IsRat d w (R + R' + radius s) (B + B' + fee s W) ∧
      dist w (y ⊞₂ z) ≤ radius s ∧
      w953472 (s.w109547 5) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z) ≤ radius s := by
  have hδ := h.tiny 6
  have w1 : 2 ≤ W := lo
  have h1 := h.tiny_one 6
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    pair (S := 4 * W) hA hy hz hδ (by linarith) (by linarith)
  have total : B + B' + fee s W ≤ 7 * s.J ^ 2 := by
    linarith only [hB,hB',(h.fee_le hi).trans h.charge_le,le_self_pow₀
      (by linarith only [h.large] : 1 ≤ s.J) two_ne_zero]
  have outside := h.signed (a := 5) (b := 2) (c := 12) (k := 2)
    (by intro n hn; omega) (by decide) (fun p => f p / 7)
      (fun p => div_nonneg (f₀ p) (by norm_num)) (fun T => by
        simp only [div_mul_eq_mul_div, ←Finset.sum_div]
        linarith only [sum T,h.payment lo hi,total])
  have reduced : w953472 (s.w109547 5) fun p : w353565 10 s.J =>
      dist (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z') ≤
        s.w109547 6 := by
    refine outside.mono le_rfl fun p hp =>
      (pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 ((loc p.1).1.trans ?_)
    rw [Sc.w109547, ←pow_mul]
    have pay : 7 * (8 * (4 * W)) ≤ s.lam ^ 2 := by
      apply le_trans (show 7*(8*(4*W)) ≤ 7*(8*(4*(s.lam * v594492 s ^ 23))) by gcongr;exact hi.trans h.width23)
      rw [sq,show 7 * (8 * (4 * (s.lam * v594492 s ^ 23))) =
        s.lam * (224 * v594492 s ^ 23) by ring]
      exact mul_le_mul_of_nonneg_left (h.absorb (by linarith only [h.big]) (by decide)) h.positive.le
    unfold Sc.w109547 at hp
    norm_num only [Nat.reduceMul]
    linarith only [mul_le_mul_of_nonneg_right pay (f₀ p.1), hp]
  have near := w933315 y' z' y z
  obtain ⟨centre, mean⟩ := w473092 (w280452 A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [w560912.w115079, hy.mean, hz.mean, add_zero])
  unfold radius
  refine ⟨_, (IsRat.w219048 hA fin range).mono (by linarith) (by linarith only [height,h.payment lo hi]),
    by linarith, reduced.mono le_rfl fun p hp => ?_⟩
  have shift := w586893 p.1 (y' ⊞₂ z').w219048 (y' ⊞₂ z')
  rw [w560912.w219048, w560912.w287306 (w280452 A), abs_neg, ← w560912.w219048] at shift
  linarith [hp, w586893 p.1 y' y, w586893 p.1 z' z,
    w933315 (A.w420401 p.1 y') (A.w420401 p.1 z') (A.w420401 p.1 y) (A.w420401 p.1 z),
    dist_triangle4 (A.w420401 p.1 (y' ⊞₂ z').w219048) (A.w420401 p.1 (y' ⊞₂ z')) (A.w420401 p.1 y' ⊞₂ A.w420401 p.1 z')
      (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z)]

theorem rounded {y z : A.M.F} {R R' B B' : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hR : R ≤ 2 * width s) (hR' : R' ≤ 2 * width s)
    (hB : B ≤ 3 * s.J ^ 2) (hB' : B' ≤ 3 * s.J ^ 2) :
    ∃ w, IsRat d w (R + R' + radius s) (B + B' + charge s) ∧
      dist w (y ⊞₂ z) ≤ radius s ∧
      w953472 (s.w109547 5) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z) ≤ radius s := by
  obtain ⟨w,rat,r,g⟩ := h.roundedAt hA (h.scale.trans h.wide) le_rfl hy hz hR hR' hB hB'
  exact ⟨w, rat.mono le_rfl (add_le_add le_rfl (h.fee_le le_rfl)), r, g⟩

end Window
end ErdosWoods.Three.Residue
