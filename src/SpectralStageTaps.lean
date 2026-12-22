import SpectralStageIntake

/-!
# Choosing the initial factors and certifying all flag depths
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

local notation "main₀" => Index.main P.plan.process.grade
local notation "scalar₀" => Index.scalar P.plan.process.grade
local notation "x₀" => (sample Ω:ℝ)
local notation "q₀" => Row.ratio y j
variable (h₀ : 1 < u) (hΩ : 1 ≤ (sample Ω:ℝ)) (hr : (sample Ω:ℝ) / Ω.lo ≤ u)
    (ht : ∀ i, u * P.bias v i ≤ t₀ i)

theorem bias_nonneg (i : Index P.plan.process.grade) : 0 ≤ P.bias v i :=
  mul_nonneg (Nat.cast_nonneg _) ((P.sheets zero_le_one i).pos v)

include ht h₀ in
theorem start_nonneg (i : Index P.plan.process.grade) : 0 ≤ t₀ i / u - P.bias v i := by
  rw [sub_nonneg,le_div_iff₀' (zero_lt_one.trans h₀)]
  exact ht i

include ht h₀ hΩ in
theorem choose_starts (D : DualPair v.resPrime r.coeff.val.toRingHom) :
    ∃ b : Index P.plan.process.grade → Jet.Initial D.Q, P.Starts b Ω t₀ u := by
  have hx : 0 < x₀ := zero_lt_one.trans_le hΩ
  have h (i : Index P.plan.process.grade) :=
    Jet.Initial.approximate D.Q (location v 0 1)
      (show 0 ≤ P.startPrice v Ω t₀ u i from
        mul_nonneg hx.le (P.start_nonneg t₀ h₀ ht i)) (mul_pos hx (sub_pos.mpr h₀))
  choose b hb using h
  exact ⟨b,hb⟩

theorem depth_floor (i : Index P.plan.process.grade) (k : Rows (P.Dimensions i)) :
    -(u * P.bias v i) ≤ (P.localFlags hu v i).weight k := by
  change Option P.plan.Out at i
  cases i with
  | none =>
    change -(u * P.bias v (Index.main _)) ≤
      (2*(k.val:ℝ)-(↑(2*m:ℕ):ℝ)) * (u * flagRate q₀ v.resPrime.val / 2)
    rw [P.bias_main]
    have h := mul_nonneg (Nat.cast_nonneg k.val)
      (mul_nonneg hu (flagRate_nonneg q₀ v.resPrime.property))
    linarith only [h]
  | some l =>
    change -(u * P.bias v (Index.scalar _ l)) ≤ (2*(k.val:ℝ)-(↑(0:ℕ):ℝ)) * 0
    rw [P.bias_scalar,mul_zero,mul_zero,neg_zero]

include hr h₀ ht in
theorem starts_upper (hb : P.Starts b₀ Ω t₀ u) (i : Index P.plan.process.grade) :
    (b₀ i).price ≤ Ω.lo * (t₀ i - u * P.bias v i) := by
  have hup : 0 < u := zero_lt_one.trans h₀
  refine le_trans (hb i).2 (le_trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ Ω.pos).mp hr) (P.start_nonneg t₀ h₀ ht i)) ?_)
  exact le_of_eq (by field_simp)

include hr h₀ ht in
theorem stage_taps (hb : P.Starts b₀ Ω t₀ u) (i : Index P.plan.process.grade)
    (k : Rows (P.Dimensions i)) :
    let H := P.stages L₀ b₀ i
    D.Q.w H.phase (H.base * Jet.monomial H.z k) ≤
      Ω.lo * (t₀ i + (P.localFlags hu v i).weight k) := by
  have h := P.starts_upper b₀ t₀ h₀ hr ht hb i
  change Option P.plan.Out at i
  cases i with
  | none =>
    refine (L₀.tap F (V.trace F) (2*m) (b₀ main₀) hr k).trans ?_
    refine le_trans (add_le_add h le_rfl) ?_
    change Ω.lo * (t₀ main₀ - u * P.bias v main₀) +
      Ω.lo * (k.val * (u * flagRate q₀ v.resPrime.val)) ≤
      Ω.lo * (t₀ main₀ + (2*(k.val:ℝ)-↑(2*m:ℕ)) * (u * flagRate q₀ v.resPrime.val / 2))
    rw [P.bias_main]
    exact le_of_eq (by ring)
  | some l =>
    refine le_trans (le_of_eq
      ((b₀ (scalar₀ l)).scalar_tap (enumerate v F (Function.curry (P.residual l)) x₀) k)) ?_
    refine h.trans ?_
    change Ω.lo * (t₀ (scalar₀ l) - u * P.bias v (scalar₀ l)) ≤
      Ω.lo * (t₀ (scalar₀ l) + (2*(k.val:ℝ)-↑(0:ℕ)) * 0)
    rw [P.bias_scalar,mul_zero,sub_zero,mul_zero,add_zero]

#print axioms choose_starts
#print axioms stage_taps


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
