import SelectedCascadeDebit

/-!
# Passing the simultaneous comparison to calibrated populations

The dimension and mean convergence arguments follow OpenAI's
`PowerPrice.Zoom`, with a single combined allowance for geometric
and torus charges for the deformed state.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice Asymptotic Filter Topology

namespace Beam
variable {K A S J : Type} [Field K] [NumberField K] [Field A] [Fintype S]
  {e : K →+* A} {P : Gauss.System e} {ι : S → Type} [∀ s, Fintype (ι s)]
variable (Z : Zoom P) {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (R : ∀ n, Rig A (X n) ι) (Q : ∀ s, ι s → ℝ)

def Landing (m : S → ℝ) (α : ℝ) {κ : ℝ} (hk : 0 < κ) (c : ℝ) : Prop :=
  ∃ f : Z.I → ℝ, mk Z.U f ≤ const Z.U c ∧
    ∀ᶠ j in Z.U, ∃ (B : (K →+* ℂ) → Body P.cold.lab (X (Z.b j))) (a : ℝ),
      Ready Q m α (R (Z.b j)) P (Nat.cast_pos.mpr (Z.b_pos j)) hk B a ∧
      (𝔼 σ, (high (R (Z.b j)) P (B σ) -
        (R (Z.b j)).cold P (PowerPrice.wt Q (Z.b j)))) + κ*a ≤ f j

theorem debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => (R (Z.b j)).debit P V (κ/Z.b j) (PowerPrice.wt Q (Z.b j)) 0 := by
  unfold Rig.debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen, warm, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg

theorem dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (R (Z.b j)).trial.dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, Rig.trial_dim]
  simp only [div_eq_mul_inv]
  ac_rfl

private lemma close {a c κ W y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*y := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*y + W * (κ/(1+q) * y)) atTop
      (𝓝 (c + κ*y)) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*y)
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)

variable [Costs] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem passage (hp : Core P) {m : S → ℝ}
    (hr : Payable Z R Q m) {α κ c : ℝ} (hk : 0 < κ)
    (h : Landing Z R Q m α hk c)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    (V : Finset (FinPlace K)) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ c + κ * ∑ s, m s * lossRate α := by
  obtain ⟨f,hf,ha⟩ := h
  apply close (W := ∑ v ∈ V, v.place.weight)
  intro q hq
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R Q (valid hp) V hk g hb hg).trans ?_
  refine le_trans (b := mk Z.U (fun j => f j + κ/Z.b j * (R (Z.b j)).trial.dim +
    (1+q+∑ v ∈ V, v.place.weight) *
    (R (Z.b j)).drop P (PowerPrice.wt Q (Z.b j))
       (charges m α (Z.b j) (κ/(1+q))))) ?_ ?_
  · apply mk_mono
    filter_upwards [ha] with j hj
    obtain ⟨B,a,hr',he⟩ := hj
    refine (hr'.empirical hp V hq).trans (add_le_add ?_ le_rfl)
    rw [add_right_comm]
    exact add_le_add he le_rfl
  rw [mk_add, mk_add, dim_vanish Z R hX, add_zero, map_add]
  apply add_le_add hf
  rw [mk_const_mul, const_mul]
  exact smul_le_smul_of_nonneg_left (hr α _ (by positivity))
    (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))

#print axioms passage
end Beam
end ErdosWoods.Comparison.Orders.Cascade
