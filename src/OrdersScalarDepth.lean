import OrdersScalarPrice

/-! # Depth conditions for all panels of a fixed division -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)

open Cone ProbeCalculus WindowPrice Jet.Scalar

open Filter
variable {v A Y f}

omit [IsGalois ℚ E] in
private theorem fee_bound (N : List (Jets.Slot v.resPrime E)) {a w : ℝ}
    (ha : 0 ≤ a) (h : w ≤ a) : fee v.resPrime N w ≤ N.length * a := by
  induction N with
  | nil => simp [Jet.Scalar.fee]
  | cons i N ih =>
    have hp := prime_gt v.resPrime
    have hc : w / (v.resPrime.val:ℝ)^i.1 ≤ a := by
      apply le_trans (div_le_div_of_nonneg_right h (by positivity))
      exact div_le_self ha (one_le_pow₀ hp.le)
    simp only [Jet.Scalar.fee,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

omit [IsGalois ℚ E] in
private theorem enough_depth (Y : Division (Haar.base v.resPrime) C)
    (Q : Prism v.resPrime E) (U : ℝ → List (Jets.Slot v.resPrime E)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ G : ℕ in atTop, ∀ t : ℝ, (G:ℝ)^60 ≤ t → ∀ w ≤ (G:ℝ)^59, ReadyAt Y U Q (c*t) w := by
  have h₀ (D : Y.parts) := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    ((|interaction Q (U (sample D))| + (U (sample D)).length) / (D.val.lo * c)))
  filter_upwards [eventually_all.mpr h₀,eventually_ge_atTop 1] with G h hG t ht w hw D hD
  let u := U (sample D)
  have hg : 1 ≤ (G:ℝ) := by exact_mod_cast hG
  have hp := mul_pos D.pos hc
  have h₁ : |interaction Q u| + u.length ≤ D.lo*c*G := by
    rw [mul_comm (D.lo*c)]
    exact (div_le_iff₀ hp).mp (h ⟨D,hD⟩)
  calc
    _ ≤ |interaction Q u| * (G:ℝ)^59 + u.length * (G:ℝ)^59 :=
      add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hg)))
        (fee_bound u (by positivity) hw)
    _ ≤ D.lo*c*G*(G:ℝ)^59 := by rw [←add_mul];gcongr
    _ ≤ D.lo*(c*t) := by
      rw [mul_assoc (D.lo*c),←pow_succ',←mul_assoc]
      exact mul_le_mul_of_nonneg_left ht hp.le

omit [IsGalois ℚ E] in
theorem front_log_le (v : FinPlace E) (ℓ : ℕ) [NeZero ℓ] : -log (v.abv (ℓ:E)) ≤ log ℓ := by
  rw [Selected.nat_log v (NeZero.ne _),←log_pow]
  have hp := v.resPrime.property.pos
  refine log_le_log (by positivity) ?_
  exact_mod_cast (Nat.le_of_dvd (NeZero.pos ℓ) (Nat.ordProj_dvd ℓ v.resPrime.val) :
    v.resPrime.val^ℓ.factorization v.resPrime.val ≤ ℓ)

namespace Active
variable {B : ErdosWoods.Comparison.Orders.Tree.Shape}
theorem depths (U : B.Leaf → Board E A → ℕ) (Q : Prism v.resPrime E)
    (Y : Division (Haar.base v.resPrime) C) :
    ∀ᶠ G : ℕ in atTop,
      (∀ t : ℝ, (G:ℝ)^60 ≤ t → Deep U Q Y t) ∧
      (∀ t : ℝ, (G:ℝ)^60 ≤ t → ∀ ℓ : ℕ, [NeZero ℓ] → log ℓ ≤ (G:ℝ)^59 →
        frontDeep U Q Y ℓ t) := by
  filter_upwards [eventually_all.mpr fun l => enough_depth Y Q
      (enumerate v A (Function.curry (U l))) (scale_pos l),
    enough_depth Y Q (enumerate v A (Function.curry (fun w => ∑ l, U l w))) zero_lt_one] with G h h'
  refine ⟨fun t ht l => h l t ht _ (by positivity),fun t ht ℓ _ hl => ?_⟩
  simpa only [frontDeep,one_mul] using h' t ht _ ((front_log_le v ℓ).trans hl)

#print axioms depths
end Active
end ErdosWoods.Comparison.Orders.Radicals
