import Three.Residue.ShortDual
import Three.Residue.ExtensionRate
import P.M75696
import P.M46390
import P.M40305
import P.M22820
import Three.Residue.Quadratic

/-!
# Height comparison for one extension

Adapt Project 11, M27142. Keep its local norm and contact estimates
unchanged. We use the explicit good reduction and charge the global
error in units of the exact factor Tℓ.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open v645675 w439130.E.w969710
open w439130.E.w999802 (w875686)
namespace Window
variable [v080436] {s : Sc} (win : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include win

include hA
open w601711

theorem grid {j Q : ℕ}
    {𝒮 : w181769.w889322 A 2 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
    (U : w181769.v232698 d 𝒮 j (shortCount (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂)
    (hj : j < 2) (hQ : 1 ≤ Q) (w463900 : Real.log Q ≤ 2 * s.J)
    (he₁ : ε₁ ≤ w485201 s 4) (he₂ : ε₂ ≤ w485201 s 4) (w731726 : D₁ ≤ s.J ^ 2 / 2)
    (w027689 : D₂ ≤ s.J ^ 2 / 2) :
    ∃ h, IsRat d h (factor s * (32 * v594492 s))
        (factor s * (D₁ + D₂ + slopeCost s * Real.log Q + overhead s)) ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 h)
        ((𝒮 p).v133105 (w512847 p.1 (v272779 _) (fun v => v467792 v • U.x p v) Q)) ≤
          shortSum (v594492 s) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := by
  have lines : w850933 := v094498
  have w316019 : ShortEstimate := shortEstimate shortDual w775235
  have w898510 : QuadraticLoss := quadraticLoss
  have ht := win.big
  have hl : v594492 s ^ 20 ≤ s.lam := win.room (by decide)
  have t1 := win.one
  have w599581 := ht.trans win.tl
  have hw := win.window
  have w683593 := win.prime_pos
  have w513829 : 10 ^ 6 ≤ s.J := ht.trans win.size.tJ
  have hk : ((shortCount (v594492 s) + 2 : ℕ) : ℝ) ≤ s.lam := shortCount_le ht hl
  have hk' : (shortCount (v594492 s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have w404670 : (shortSum (v594492 s) : ℝ) = 2 + (shortCount (v594492 s) : ℝ) / 2 := shortSum_coe _
  have w152520 : (0 : ℝ) ≤ shortCount (v594492 s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (v066965 s) s.lam := hw.w406919
  have w888618 : lo (v066965 s) s.lam ≤ s.lam := hw.lo_le
  have w352372 : 1 ≤ (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam := by rw [w404670]; nlinarith
  obtain ⟨y, z, R, r, hR, w573381, hDz, w305471⟩ := win.expand hA U hj w731726 w027689
  choose hf hz w850081 hy hzy w924030 using w573381
  have w673276 : ∑ v, d.D (z v) ≤ s.J ^ 3 :=
    hDz.trans (by rw [←mul_assoc]; exact win.total w731726 w027689)
  have hrange : 16 * (R:ℝ) ≤ s.lam ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (win.range R hR) (by norm_num)) ?_
    linarith only [mul_le_mul_of_nonneg_left
      (win.absorb (by linarith only [win.big] : 16 ≤ v594492 s) (show 2 < 40 by decide)) win.positive.le]
  have w418967 := win.evaluate hA z R Q hf hz hQ hk hrange w463900 w673276
  obtain ⟨w371883, w775088⟩ := v645675.w976932 hA hf hz hQ w850081
  have hhf := (w482066 hA (w220366 z R hf hz) (R := R) hQ (fun _ => rfl) (fun _ => rfl)).trans
    (add_le_add_right (win.grid_cost hR) _)
  generalize (w220366 z R hf hz).v892529 (v385319 (Q, 1)) = h₀ at w371883 w775088 hhf w418967
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (w225675 h₀.w219048 * (∑ v, w225675 (z v).w219048 - w225675 h₀.w219048)) + factor s * (narrow s * v594492 s ^ 0)
    at hhf
  push_cast at w371883
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (v645675.w147666 U.w135209 w683593) (v645675.w147666 U.lift₂ w683593)
  have w270717 : w485201 s 4 ≤ 10⁻¹ := by
    have h1 : (v594492 s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.w109547 1 ≤ 10⁻¹ := by
    rw [Sc.w109547, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, w752278, w643903⟩ := (w305471.v873474 w418967).w284972 (by linarith) w683593
  have w080981 := win.valid p
  have w992630 : ε₁ + ε₂ ≤ 2 * (v594492 s)⁻¹ ^ 4 := by
    have w574061 : w485201 s 4 = (v594492 s)⁻¹ ^ 4 := rfl
    linarith
  obtain ⟨hν, w813991, w728137⟩ := w898510 w080981 hj hε0 w992630
  have w706694 := (lines (𝒮 p) w080981 hj (U.w405995 p)).2
  have w799057 := w316019 (r := r) (r₀ := 2) (fun v => A.w420401 p.1 (y v)) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)
    w080981 hν w706694 w813991 fun v => ⟨(w194888 p.1 (y v)).2.trans (hy v), (w752278 v).trans (by linarith),
      (w194888 p.1 _).1.trans (w560912.w432460 (w280452 A) _),
      by rw [← v746865.w817772]; exact (w586893 p.1 _ _).trans (w924030 v)⟩
  have hr : r ≤ w771743 (v066965 s) s.lam j + (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : w225675 (A.w420401 p.1 (y 0)) ≤ dist (A.w420401 p.1 (y 0)) ((𝒮 p).v133105 (U.x p 0)) + w225675 ((𝒮 p).v133105 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : w225675 ((𝒮 p).v133105 (U.x p 0)) = w771743 (v066965 s) s.lam j := (w706694 _).1
    rw [(w194888 p.1 (y 0)).2, hy 0] at h1
    linarith [w752278 0]
  have hS : ∑ v, w225675 (z v).w219048 ≤ 2 * ((shortCount (v594492 s) : ℝ) + 2) + (2 + (shortCount (v594492 s) : ℝ) / 2) * r := by
    rw [← w849655]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : w225675 (z v).w219048 ≤ dist (z v).w219048 (v467792 v • y v) + w225675 (v467792 v • y v) := dist_triangle _ _ _
    rw [w889675, hy v] at h1
    linarith [w924030 v]
  have hza : ∑ v, dist (A.w420401 p.1 (z v)) (A.w420401 p.1 (z v).w219048) ≤ 2 * ((shortCount (v594492 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (v645675.w289122 p.1 _ _).trans (by rw [dist_self]; linarith [w850081 v])
  have hD := (v645675.w289122 p.1 h₀ _).trans (add_le_add w371883 ((w643903 fun v => A.w420401 p.1 (z v).w219048).trans
    (add_le_add hza le_rfl)))
  have w240097 : w225675 (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) ≤
      w225675 h₀.w219048 + dist (A.w420401 p.1 h₀.w219048) (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) := by
    have h1 := dist_triangle (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) (A.w420401 p.1 h₀.w219048) 0
    have h2 : dist (A.w420401 p.1 h₀.w219048) 0 = w225675 h₀.w219048 := (w194888 p.1 _).2
    have h3 := dist_comm (w512847 p.1 (v272779 _) (fun v => A.w420401 p.1 (z v).w219048) (Q : ℤ)) (A.w420401 p.1 h₀.w219048)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, w225675 (A.w420401 p.1 (z v).w219048) = ∑ v, w225675 (z v).w219048 :=
    Finset.sum_congr rfl fun v _ => (w194888 p.1 _).2
  rw [hsa] at w799057
  have w188591 : shortLoss (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j) (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((shortCount (v594492 s) : ℝ) + 2) =
      shortLoss (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j) (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold shortLoss
    ring
  have hdiff : ∑ v, w225675 (z v).w219048 - w225675 h₀.w219048 ≤
      shortLoss (v594492 s) (v066965 s) s.lam (w771743 (v066965 s) s.lam j) (lo (v066965 s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ shortSum (v594492 s) := by rw [w404670]; positivity
  have w971163 : 0 ≤ lo (v066965 s) s.lam := by linarith
  have hX : ∑ v, w225675 (z v).w219048 ≤ shortSum (v594492 s) * (w771743 (v066965 s) s.lam j + lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [w404670]
    have := w657519 w152520 (show r ≤ w771743 (v066965 s) s.lam j + lo (v066965 s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have w721472 : 0 ≤ v489123 (v066965 s) := by linarith [hw.w622578, hw.pos]
  have w784412 : (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam * slopeCost s =
      shortSum (v594492 s) * ((1 + 100 / (v594492 s)) * lo (v066965 s) s.lam ^ 2 * v489123 (v066965 s)) := by
    rw [slopeCost]
    ring
  have hfac : w225675 h₀.w219048 * (∑ v, w225675 (z v).w219048 - w225675 h₀.w219048) ≤ shortSum (v594492 s) * lo (v066965 s) s.lam * slopeCost s := by
    rw [w784412]
    refine w965740 dist_nonneg hT (by have := mul_nonneg w971163 hε0; linarith) hX hdiff w728137 (by positivity)
  have w119461 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.w219048, w775088.mono ?_ (hhf.trans ?_), ?_⟩
  · exact win.normalized_range R hR
  · change _ ≤ factor s * _
    change _ ≤ Real.log Q * (factor s * slopeCost s) at w119461
    rw [←mul_assoc] at hDz
    change _ ≤ factor s * (D₁ + D₂ + narrow s) at hDz
    linarith only [hDz,w119461,mul_le_mul_of_nonneg_left (Window.charge_grid (s:=s)) win.factor_pos.le]
  · refine (w305471.v873474 w418967).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : shortCount (v594492 s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans (win.lJ.trans (this.trans q.2.1))
    have hc := v645675.w224038 (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [w379801.w233226 _ hc]
    have h4 : ∑ v, dist (A.w420401 q.1 (z v)) ((𝒮 q).v133105 (v467792 v • U.x q v)) ≤
        2 * ((shortCount (v594492 s) : ℝ) + 2) + (2 + (shortCount (v594492 s) : ℝ) / 2) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← w849655]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [w379801.w460046]
      have d1 := dist_triangle (A.w420401 q.1 (z v)) (v467792 v • A.w420401 q.1 (y v)) (v467792 v • (𝒮 q).v133105 (U.x q v))
      rw [w903466.v039638] at d1
      have d2 : dist (A.w420401 q.1 (z v)) (v467792 v • A.w420401 q.1 (y v)) ≤ 2 := by
        rw [← v746865.w817772]
        exact (w586893 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (v467792 v))
      linarith
    have h5 := (v645675.w289122 q.1 h₀ _).trans (add_le_add w371883 ((h₂ fun v => (𝒮 q).v133105 (v467792 v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [w404670]
    have := w657519 w152520 (le_refl (lo (v066965 s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end Window
end ErdosWoods.Three.Residue
