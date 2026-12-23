import P.M54083

/-!
# Powers of a good prime

The positive translation hypothesis suffices for the approximation in
P.M54083. In particular this step does not need the small-weight
height estimate, or a negative translation hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.WeightsLift
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {n : ℕ} {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

open w403962.w816080.w444176
open private w693725 w496188 from P.M54083

theorem powers (hb : K.w919035) (hp : K.w007501) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → w403962.w226370} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.w325583 Z z α γ a y 28) :
    K.level.w992336 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.w544112 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → w110946 (A := A) (q := q) Z
        ((A.pl q).v885041 ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 27) := by
  obtain ⟨f, hf, B, hB, w424931⟩ := hp Z z α γ a y hc
  refine ⟨B, hB, fun q hqW w713750 m w328243 w513829 => ?_⟩
  have w424931 := (w424931 q hqW w713750 m).trans
    (mul_le_mul_of_nonneg_left (hb.w216088 (show 28 ≤ 60 by decide)) m.cast_nonneg)
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have w504035 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have w740289 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.w544112) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), w504035, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.w544112) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.w108856 60), mul_comm]
      exact hb.w987722.2.1
    have h3 := hb.w402796 hb.w987722.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.w987722.1.le (hb.w108856 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := w421510 Z (w626543 Z α γ 1 (u : ℤ))
    z 0 _ hc.w024166
    (w893123 Z z 0 hc.w024166 α γ hc.ne (u : ℤ))
  have w479898 : w403962.w587580 (w982874 g Z) (w626543 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have w320935 : w403962.w587580 (w982874 g Z) (w626543 Z α γ 1 (u : ℤ)) K.π :=
    le_trans w479898 (div_le_self hb.w987722.1.le (hb.w429866 20))
  have happ : w975189 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      w626543 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [w975189, w626543, hu]
    · simp [w975189, w626543, hβ]
  refine ⟨g, happ ▸ w479898, ?_⟩
  have w578897 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.w717789 28 := hb.w823120 (by decide)
  have w977455 := w977628 hb (Z' := w626543 Z α γ 1 (u : ℤ)) g hc.w024166 hc.w641148 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.w811410 (show 0 < 59 by norm_num))
  have hy := w876224.w087583 hb hc.w456294 hc.rep
  have w445181 : w626543 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [w626543]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [w445181] at h0
  have d0 := w876224.w890664 hb w977455.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.w717789 28 :=
    w496188 w578897 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.w876224 (w626543 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.w717789 28) 99 1 :=
    w876224.w606910 hb w320935 (w876224.smul hb g hc.w024166.1 hy)
  have hU := hf u (by rw [w504035]; exact Real.exp_le_exp.2 w513829)
  have d1 := w876224.w890664 hb (w977455.2.2 w320935) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.w527087 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.w717789 28 :=
    w496188 w578897 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have w247376 : g • (A.pl q).v885041 ((m : ℝ≥0) • y) = (A.pl q).v885041 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.w504797 q g ((m : ℝ≥0) • y) 0 ((A.pl q).v885041 0)).1]
    exact congrArg _ (A.w527087 g _ y)
  have e1 := (w693725 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have w694113 := (w693725 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left w160042 (Nat.cast_nonneg m))
  rw [dist_comm] at w694113 w424931
  have w620640 := mul_le_mul_of_nonneg_left (hb.w057182 (show 27 < 28 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have w049095 : 0 ≤ (m : ℝ) * K.w717789 28 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.w978070 28).le
  rw [w247376]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.w717789 28) + m * K.w717789 28 + m * (4 * K.w717789 28) := by gcongr
    _ ≤ m * K.w717789 27 := by linarith

end ErdosWoods.Three.WeightsLift
