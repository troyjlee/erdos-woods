import Three.Residue.Amplification
import Three.Residue.Projection
import Three.Residue.Local

/-!
# Adding a frequency row and reserving room for projections

We only need the reduction conclusion of P.M64302. A single
rounded addition with the small frequency term costs at most one projection credit.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w357961.w080701.v887503
open w439130.E.w999802
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem short_room : 1000 * s.lam * v594492 s ^ 2 ≤ shortWidth s := by
  letI : TowerRow := ⟨2⟩
  simpa using h.short_width (k:=0) (by decide)

theorem short_floor : 10^6 ≤ shortWidth s := by
  have a := h.short_room
  exact h.big.trans (h.tl.trans ((le_mul_of_one_le_right h.positive.le
    (one_le_pow₀ h.one (n:=2))).trans (by linarith only [a,mul_pos h.positive (sq_pos_of_pos h.pos)])))

theorem width_room : 1000 * s.lam * v594492 s ^ 2 ≤ width s := by
  letI : TowerRow := ⟨2⟩
  simpa using h.boost_width (k:=0) (by decide)

theorem width_floor : 10^6 ≤ width s := h.big.trans (h.tl.trans h.wide)

theorem fund_le : 1000 * fund s ≤ s.J^2 := by
  rw [fund, ← mul_assoc]
  exact (h.funded (le_trans (by linarith only [h.big] : 1000 * 1000 ≤ v594492 s)
    (le_self_pow₀ h.one (by decide)))).trans (by linarith only [h.small_mass, sq_nonneg s.J])

theorem fund_pos : 0 < fund s := by
  have ht := h.pos
  have hl := h.positive
  exact mul_pos (by norm_num) h.credit_pos

theorem cost_small : charge s ≤ s.lam ^ 2 := by
  refine le_trans h.charge_height ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (h.room (by decide)) h.positive.le

theorem close_radius : radius s ≤ 1 := h.radius_bound.trans (h.tiny_one 5)

theorem close_loss : loss s.lam ≤ s.w109547 1 := by
  have l := h.positive
  rw [loss, Sc.w109547, pow_one, ← one_div]
  gcongr
  linarith only [l]

theorem height_bound : s.J ≤ s.J^2 := le_self_pow₀ (by linarith only [h.large]) two_ne_zero

theorem size_bumps {k : ℕ} (hk : 1 ≤ k) : s.v929462 2 10 ≤ s.v115716 2 10 k := by
  have hj : 1 ≤ (s.v929462 2 10 : ℝ) := (one_le_pow₀
    (by linarith only [h.large] : 1 ≤ s.J)).trans h.domain.1
  refine le_trans ?_ (w622667 (by exact_mod_cast hj) hk)
  simp [Sc.v115716]

theorem smul_scale : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ h.positive.le

theorem scaled_error : s.lam * s.w109547 1 = 1 := by
  rw [Sc.w109547, pow_one, mul_inv_cancel₀ h.positive.ne']

variable {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include hA

theorem augment {q : ℕ} [NeZero q] (W : w131897 → ZMod q) {u : A.M.F} {R D : ℝ}
    (hW : w369767 W) (hq : 400 * Real.log q ≤ v594492 s ^ 2)
    (hu : IsRat d u R D) (hR : R ≤ width s) (hD : D ≤ s.J^2/10) :
    ∃ v, IsRat d v (R + s.lam * v594492 s ^ 2 + 1) (D + credit s) ∧
      w953472 (s.w109547 1) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 v)
          (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W) ≤ 2 := by
  have hH : 400 * H W ≤ v594492 s ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hF, nr⟩ := h.frequency hA W hW.1 (by linarith only [hH,w763856 W])
  have hs := hF.smul hA s.w900349
  rw [h.smul_scale, ← sq] at hs
  have j2 := h.height_bound
  have l2 := h.power (show 2 ≤ 2 by decide)
  have j := h.large
  have l := h.scale
  have w := h.width_floor
  obtain ⟨v, hv, -, red⟩ := h.rounded hA hu hs (by linarith) (by linarith only [h.width_room,w])
    (by linarith) (by linarith)
  refine ⟨v,hv.mono (by linarith only [h.close_radius]) ?_,red.mono (h.shrink (by decide)) ?_⟩
  · have b : 2 * s.lam ^ 2 ≤ credit s := by
      calc
        _ ≤ s.lam * s.lam ^ 2 := by gcongr
        _ = s.lam ^ 3 := by ring
        _ ≤ credit s := (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 3)).trans h.credit_floor
    linarith only [h.cost_small,b]
  · intro p hp
    have hn : dist (A.w420401 p.1 (s.w900349 • F))
        (s.w900349 • w851296 (A.res p.1) W) ≤ 1 := by
      rw [v746865.w817772, w903466.v039638, h.smul_scale, ← w405871 p.1 hW.1, ← h.scaled_error]
      exact mul_le_mul_of_nonneg_left
        (((w586893 p.1 _ _).trans nr).trans (h.shrink (by decide))) h.positive.le
    have step := w933315 (A.w420401 p.1 u) (A.w420401 p.1 (s.w900349 • F))
      (A.w420401 p.1 u) (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self] at step
    exact (dist_triangle _ _ _).trans ((add_le_add hp step).trans
      (by linarith only [hn,h.close_radius]))

end Window
end ErdosWoods.Three.Residue
