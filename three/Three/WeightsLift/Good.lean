import P.M17789
import Three.WeightsLift.Powers

/-!
# A simultaneous good prime

In the second part of P.M17789 only the power approximation requires
a translation. We pass that positive hypothesis explicitly.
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

open private w444176.w919035.w520487 w348423.w293258 from P.M17789

theorem good (hN : K.w919035) (hp : K.w007501) (hs : w554842 K dep τ)
    (R : w348423 K dep τ) (w867326 : List (ι → ℝ≥0)) (M : ℤ) (w965095 : w867326.length ≤ K.Q)
    (hM : M ≠ 0) (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), w319818 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, R.w489553 q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := w982958.w485728
  have hμ := hN.w837146
  have w878374 := w028742 K.level (Finset.univ : Finset (w480783 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + w719274 K dep (w473205 K dep x.1 x.2) + K.w544112 ≤
        w719274 K dep (w473205 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → w110946 (A := A) (q := P) R.Z
        ((A.pl P).v885041 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (w473205 K dep x.1 ((x.2 : ℕ) + 1))
          (v (w473205 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (w473205 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11)))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1)
      · exact w845546 K.level _ _ _ _
          (powers hN hp (w348423.w293258 hN hs R x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact w845546 K.level 0 _ _ _
          (w068332 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.w623600 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.w595336.1.v246168 hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num))
  have w094007 := w028742 K.level w867326.toFinset K.level.w068945
    (fun ω P => A.v345744 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => w845546 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.w000284 ω).1.low hN (hN.w037240 60))) le_rfl
      fun P _ hP => hP.1
  have w837422 := w155634 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using w625586)
  have w590955 := w159718 K.level _ _ _ _ (w159718 K.level _ _ _ _ w878374 w094007) w837422
  have hU : ((Finset.univ : Finset (w480783 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (w525460 hN hs).2.1
  have w075174 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.w360916 (show 1 ≤ 15 by norm_num)
  have hC : (w867326.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le w867326).trans w965095) w075174
  have w686241 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.w360916 (show 1 ≤ 20 by norm_num))
      hN.w705503.le).trans hN.w259884
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.w768790]) hμ
  have w568057 := mul_le_mul_of_nonneg_right hU hμ
  have w144644 := mul_le_mul hC hN.w456622.2.1 hN.w456622.1 (hN.w108856 15).le
  have w715732 := mul_le_mul_of_nonneg_right (hN.w473987 (show 15 < 60 by norm_num)) hμ
  have w214103 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.w108856 15).le hμ
  obtain ⟨q, hq, ⟨w569101, w075690⟩, w780477, -⟩ :=
    w612237 K.level _ _ w590955 (hN.w580372 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.w768481 := (K.level.w535101 q hq).2
  have w881253 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have w811480 := w444176.w919035.w520487 hN
  have w372620 := hN.w169921.2.1
  have hzJ := hN.w169921.2.2.1
  have w065034 : K.w861225 ≤ K.J := div_le_self hN.w705503.le (hN.w429866 11)
  set m := ⌊(K.w861225 - K.w544112) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.w861225 - K.w544112) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) w881253.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 - K.w544112 :=
    (le_div_iff₀ w881253).1 (Nat.floor_le hpos)
  have hlo : K.w861225 - K.w544112 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ w881253).1 (Nat.lt_floor_add_one _)
  have w155656 : 0 < m := Nat.floor_pos.2 ((one_le_div w881253).2 (by linarith))
  refine ⟨q, m, ⟨hq, w155656, by linarith, hhi, fun β i hi => ?_⟩, w780477,
    fun ω hω => w075690 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 11 + 1 := Nat.lt_of_succ_le (hi.trans (w614258 hs _).2.1)
  have w328243 : (m : ℝ) * Real.log (q : ℕ) + w719274 K dep (w473205 K dep β i) + K.w544112 ≤
      w719274 K dep (w473205 K dep β (i + 1)) := by
    rw [w197139 β hi1.le, w197139 β hi1]
    push_cast
    linarith
  exact w569101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ w328243 (by linarith [hN.w169921.1])

end ErdosWoods.Three.WeightsLift
