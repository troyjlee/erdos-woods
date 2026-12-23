import Three.Residue.Entropy

/-!
# Transferring a projected local comparison

The elementary incidence estimates replace the filter estimates in
M50577 and M95535. The grid is complete at the present cutoff.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory
namespace Window

variable [v080436] {s : Sc} (win : Window s)
include win

theorem two_inputs (p : w353565 10 s.J) (W : w630197 p.1) [W.IsDense]
    (x x' : (w131897 → ZMod ((p.1 : ℕ) ^ 2)) → W.M.F) (X Y : w131897 → ℤ)
    (Q : ℤ) (E' : w131897 → ZMod ((p.1 : ℕ) ^ 2))
    (hx : w762319 x) (hx' : w762319 x') (le : Le x (w851296 W))
    (w104601 : w323743 s 2 10 (fun ω => X ω + Q * Y ω))
    (w143549 : w369767 E') (hi : Indep E' (fun ω => X ω + Q * Y ω))
    (w671070 : v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧
      v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤
          s.w109547 1 := by
  obtain ⟨L₀, w931784, w080451⟩ := w104601.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ :=
    w181769.w573522 (win.budget p) hx hx' le w931784 w080451 w143549 hi w671070
  exact ⟨E₁,E₂,hu,hpr,fun E hE => (hd E hE).trans
    (win.entropy_step (by have := win.size.Jpos; positivity) le_rfl le_rfl)⟩

variable {A : v746865} {d : v622112 A} (𝒮 : w181769.w889322 A 2 10 s)

theorem change (ς e : ℝ) (y : A.M.F)
    (x : ∀ p, (w131897 → ZMod ((p.1 : ℕ) ^ 2)) → (𝒮 p).W.M.F) (V V' : w131897 → ℤ)
    (hx : ∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) (w104601 : w323743 s 2 10 V')
    (w260862 : v780494 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5)
    (h : w181769.w076961 𝒮 ς e y x V) : w181769.w076961 𝒮 ς (e + s.w109547 1) y x V' := by
  have w513829 : 4 ≤ s.J := by linarith only [win.big, win.size.tJ]
  refine w953472.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, w405995, w305471⟩ := w104601.2 p
  have w271445 : 0 ≤ s.J⁻¹ := by positivity
  have w437510 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : w648824 s E₀ V := by
    refine ⟨w405995, (w181844.w268309 w305471 w260862 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, w398963, w398963, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 4)]
  have w560302 : v780494 (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (w181844.w268309 w305471 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 4), mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 3),
        pow_nonneg w271445 3]
  have w755921 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ w271445 w437510 3).trans (by norm_num)
  have le : w838105 0 (x p) fun E => (1 : ℝ≥0) • w851296 (𝒮 p).W E := by simpa only [one_smul] using v171196.1 (hx p).2
  have move := w670055 (hx p).1 le w405995 hE.1 w560302 w755921
  have hroot := win.entropy_step (pow_nonneg w271445 3) le_rfl (win.budget p).w746282
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [w379801.w739804]
  refine move.trans ?_
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  exact (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 8 by norm_num) (Real.sqrt_nonneg _)).trans hroot

variable (hA : d.w339979 2000)
include hA

theorem truncate (ς e R B : ℝ) (y : A.M.F)
    (x : ∀ p, (w131897 → ZMod ((p.1 : ℕ) ^ 2)) → (𝒮 p).W.M.F) (V : w131897 → ℤ)
    (hx : ∀ p E, w369767 E → w523772 (x p E) ∧ w225675 (x p E) ≤ 1 ∧ (x p E).v463997 = 0)
    (w104601 : w323743 s 2 10 V) (w772462 : ς < 1) (he : e ≤ 1 / 2)
    (hy : IsRat d y R B) (h : w181769.w076961 𝒮 ς e y x V) :
    ∃ y', IsRat d y' (v594492 s + 1) B ∧ w181769.w076961 𝒮 ς (e + s.w109547 1) y' x V := by
  have ht := win.big
  have w344057 := win.tl
  have hn := win.prime_pos
  set a := (v594492 s).toNNReal
  have ha : (a : ℝ) = (v594492 s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(v594492 s) ≤ (v594492 s) := by
    have : 10 ≤ √(v594492 s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (v594492 s) by linarith)]
  have w305471 : ∀ p E, w369767 E → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E)) ≤ e →
      dist (A.w420401 p.1 (y.v311397 a)).w219048 ((𝒮 p).v133105 (x p E)) ≤ e + s.w109547 3 ∧
        |(y.v311397 a).v463997| ≤ e + s.w109547 3 := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := win.clip (x p E) a sub (ha.trans_le (w344057.trans (le_self_pow₀ (by linarith) three_ne_zero)))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (w560912.w743507 a).dist_le_mul (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E))
    rw [← w379801.w739804, w379801.w380733, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← v746865.w757567] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := w473092 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.w420401 p.1 (y.v311397 a))
      (((𝒮 p).w839020 _).1.trans mean)
    rw [v746865.w194888] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := w953472.w284972 h w772462 hn
  obtain ⟨E, hE⟩ := win.local_lift w104601 p
  have mean := (w305471 p E hE.1 (hp E hE)).2
  have tiny := win.shrink (show 1 ≤ 3 by decide)
  have w755921 : s.w109547 3 ≤ 1 / 2 := by
    have step := win.step win.scale 0
    linarith only [tiny,step,win.tiny_one 0]
  refine ⟨_, (hy.v311397 hA a).mono (by linarith) le_rfl, w953472.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.w767305]
  exact (w305471 p E hE.1 (H E hE)).1.trans (by linarith)

end Window
end ErdosWoods.Three.Residue
