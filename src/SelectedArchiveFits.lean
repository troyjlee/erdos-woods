import SelectedArchiveRoute
import OrdersScalarDepth
import OrdersTriangularPortal
import OrdersStageWindows

/-! # Uniform room for the prefix and contact terms -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Archive
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Discount
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) (Q : Prism v.resPrime E)
    {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
    {γ : Type} (w : Board E A → γ → ℕ) {B : Band}
    {g : Gal(E/ℚ)} {i : ℕ} {I : A.Piece} {z : Slot v.resPrime E}
open Cone ProbeCalculus WindowPrice

variable [Fintype γ]


theorem value_le (q : ℕ) [NeZero q] (j : Slot v.resPrime E) :
    Q.ev j (Q.of (q:𝓞 E)) ≠ 0 ∧ Q.w j (Q.of (q:𝓞 E)) ≤ log q := by
  constructor
  · rw [Q.ev_of]
    exact (map_ne_zero_iff j.2 j.2.injective).mpr (by simp [NeZero.ne q])
  · have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
    rw [fee_order Q]
    exact (div_le_iff₀ (by positivity)).mpr ((front_log_le v q).trans
      (le_mul_of_one_le_right (log_nonneg (by exact_mod_cast NeZero.pos q)) (one_le_pow₀ hp)))

omit [Fintype γ] in
theorem fits (q : ℕ) [NeZero q] {d T : ℝ} {H : ℕ} (hw : ∀ x i, w x i ≤ H)
    (hT : d + H * log q ≤ T) :
    (channels v A Q Y w).Fits (q:𝓞 E) (fun _ => d) (fun _ => T) := by
  intro B hB i j hj
  obtain ⟨ne,le⟩ := value_le v Q q j
  refine ⟨ne,?_⟩
  change _ ≤ B.lo * (T - d)
  rw [depth v A Q Y w hB hj]
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast NeZero.pos q)
  have hh : 1 ≤ B.lo := (Y.under B hB B.lo_mem).1
  apply le_trans _ (le_mul_of_one_le_left (show 0 ≤ T - d from
    le_trans (by positivity) (show (H:ℝ)*log q ≤ T-d by linarith)) hh)
  exact (mul_le_mul (Nat.cast_le.mpr (hw _ _)) le (Q.w_nonneg ..) (by positivity)).trans
    (by linarith)

open Filter
theorem room : ∀ᶠ d : ℝ in atTop,
    ∀ B ∈ Y.parts, ∀ i, interaction Q (labels v A w B i) ≤ B.lo*d := by
  filter_upwards [(eventually_all_finite Y.parts.finite_toSet).mpr fun B _ =>
    eventually_all.mpr fun i => eventually_ge_atTop (interaction Q (labels v A w B i) / B.lo)]
      with d hd
  intro B hB i
  rw [mul_comm]
  exact (div_le_iff₀ B.pos).mp (hd B hB i)

#print axioms fits
end ErdosWoods.Comparison.Orders.Radicals.Archive
