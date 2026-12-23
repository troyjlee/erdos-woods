import P.M86149

/-!
# Matrix error at the D₄ mesh

Following §12, keep the factor k in the error k/Q^10 in P.M86149.
After multiplication by Q^6 λ its contribution is k D₄.
The quadratic term costs at most k D₄ more. The remaining terms
are bounded by 2 k D₄ using D₄² = λ D₈ and Q ≥ 100.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Slopes
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
open w403962 w403962.w816080 w403962.w816080.v235887 w403962.w816080.v235887.v295377

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

open private w770684 from P.M86149

theorem matrix_sum (h : K.w919035) (k w733626 ny : ℝ) (hk₁ : K.w717789 4 ≤ k)
    (hk₂ : k ≤ 2 * K.w717789 4) (hnx : w733626 ≤ K.Q * K.w014017) (hny : ny ≤ w733626 + k) :
    K.tight 10 * ny +
        (K.Q : ℝ) ^ 6 * K.w014017 * (K.w717789 33 + k / (K.Q : ℝ) ^ 10 + K.level.w675907)
            +
        K.w717789 40 + 2 * K.tight 9 * K.w014017 + k ^ 2 / 2 +
        K.tight 10 * (2 * w733626 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      4 * (k * K.w717789 4) := by
  have w378092 := h.w355061
  have hk₀ : 0 ≤ k := (h.w978070 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 6 * K.w717789 33 = K.w717789 27 := h.w257874 rfl
  have e₂ : (K.Q : ℝ) ^ 6 * K.w014017 * (k / (K.Q : ℝ) ^ 10) = k * K.w717789 4 := by
    have hQ := h.w955518.ne'
    rw [K.w057680]
    field_simp
  have e₄ : K.w014017 * K.level.w675907 ≤ K.w717789 33 := by
    refine le_trans ?_ (h.w216088 (by decide : 33 ≤ 60))
    rw [w444176.w057680, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 w378092.le
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.w108856 6).le
  have f₄ : (K.Q : ℝ) ^ 6 * K.w014017 * (K.w717789 33 + k / (K.Q : ℝ) ^ 10 +
      K.level.w675907) =
      K.w014017 * ((K.Q : ℝ) ^ 6 * K.w717789 33) +
        (K.Q : ℝ) ^ 6 * K.w014017 * (k / (K.Q : ℝ) ^ 10) +
        (K.Q : ℝ) ^ 6 * (K.w014017 * K.level.w675907) := by ring
  have w475674 := (h.tight_pos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny w475674
  have a₂ := mul_le_mul_of_nonneg_left hnx w475674
  have a₃ : K.tight 10 * (K.Q * K.w014017) = K.tight 9 * K.w014017 := by
    rw [← h.tight_step 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.w717789 60 := by
    rw [w444176.w057680]; gcongr; exact h.w416030
  have c₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h.tight_le 10) (by norm_num : (0:ℝ) ≤ 100)).trans (h.w057182 (show 4 < 10 by norm_num))) hk₀
  have c₃ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h.tight_le 9) (by norm_num : (0:ℝ) ≤ 100)).trans (h.w057182 (by norm_num : 8 < 9))) w378092.le
  have c₄ := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 8 < 27)) w378092.le
  have c₅ := h.w057182 (show 8 < 40 by norm_num)
  have c₆ := h.w057182 (show 8 < 27 by norm_num)
  have c₇ := h.w057182 (show 8 < 60 by norm_num)
  have c₈ : K.w717789 8 ≤ K.w014017 * K.w717789 8 :=
    le_mul_of_one_le_left (h.w978070 8).le h.w416030
  have p₁ : K.w717789 4 * K.w717789 4 = K.w717789 8 * K.w014017 :=
    K.w545562 4 4
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.w978070 4).le
  have p₃ : 0 ≤ K.w014017 * K.w717789 8 := mul_nonneg w378092.le (h.w978070 8).le
  rw [f₄, e₁, e₂]
  linarith

theorem matrix (h : K.w919035) (hs : w554842 K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : w689164 (G.v995607 dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).w907786 p = 0)
    (w815496 : w241653 K a.q a.Λ a.frame ω p) (hx : x.v783589 a.w736792) (hw : w756867 x ≤ K.Q) :
    w620020.w653858 d a.q p (x.eval V.w130487) ≤
      K.J * w530770 (w560912.v777704 (x.eval V.w130487)).w219048 (V.rep 0 fun β => ω (G.w036615.v153197 β)).w219048 +
        4 * K.w717789 4 * K.J := by
  obtain ⟨-, hrp, -, hnx, w252782⟩ := V.rep_spec 0 (fun β => ω (G.w036615.v153197 β)) fun β => ⟨by simp, hω _⟩
  have hrp := hrp.mono h (h.radius_le 33) le_rfl le_rfl
  have hfin := V.w338160 0 (fun β => ω (G.w036615.v153197 β))
  generalize V.rep 0 (fun β => ω (G.w036615.v153197 β)) = y at hrp hnx w252782 hfin ⊢
  obtain ⟨w600426, w966369, w116069⟩ := V.w151701 h hs x hx hw
  generalize x.eval V.w130487 = T at w600426 w966369 w116069 ⊢
  obtain ⟨hk₁, hk₂, hk₀, w615223⟩ := h.w096356
  generalize ⌈K.w717789 4⌉₊ = k at hk₁ hk₂ hk₀ w615223
  have hQ : 1 ≤ K.Q ^ 10 := h.w037240 10
  have w800715 : K.level.w623600 y := (hrp.1.w921159 h hQ).low h
  have hind := w444176.w342079 h k w600426 w966369 w615223 hrp.1
  have w961789 : K.level.w623600 ((k : ℝ≥0) • w560912.v777704 T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := w815496 y (hrp.mono h (h.w216088 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, w460165, -, -, w546358, -⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  have hπ : 0 ≤ K.π := h.w987722.1.le
  have hμ := h.w837146
  have w074124 := w546358 K.level a.frame y _ _ _ (K.w717789 33) (10 * K.π) K.μ (hrp.w130928 h) le_rfl
    (by push_cast; linarith) (by simp)
  have w661166 := w546358 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 10) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (w116069 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.w068945 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.w473987 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.w429866 9) hμ
    linarith [h.w456622.2.1]
  have w800729 := w546358 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (w460165 K.level a.frame y _ _ _ _ _ _ w074124 w661166 w800715 w961789) le_rfl le_rfl hm
  have htop := a.topFull h _ _ hind.2
    (add_nonneg (add_nonneg (h.w978070 33).le (by positivity)) (Real.sqrt_nonneg _)) w800729
  have w942730 : k ≤ K.level.w128037 :=
    w615223.trans ((Nat.le_mul_of_pos_left _ (h.w037240 60)).trans h.low.1)
  have w108786 := w081626 d K.level.w872210.box K.level.w366885 w942730 hfin w800715.2.1
      w600426 a.w907786 hp
    h.w705503.le (h.tight_pos 10).le hdist (hb y) htop w252782
  have hC : K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.w128037 := by exact_mod_cast K.level.w366885
    have w463900 : Real.log (2 * K.level.w128037) ≤ 2 * K.level.w128037 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037)
        ≤ K.level.w888671 * K.level.w128037 * (2 * K.level.w128037) :=
          mul_le_mul_of_nonneg_left w463900 (mul_nonneg K.level.w872210.nonneg (by linarith))
      _ = 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.w194281
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (matrix_sum h k _ _ hk₁ hk₂ hnx
    (w770684 y T k)) h.w705503.le
  have w592256 : √(8 * (K.level.w128037 : ℝ) * K.level.η) = K.level.w675907 := rfl
  rw [w592256] at w108786
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith


end ErdosWoods.Three.Slopes
