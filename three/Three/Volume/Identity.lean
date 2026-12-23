import Three.Volume.Transfer
import P.M04007
import P.M77216

/-!
# Evaluation of two-scale atoms

Adapted from the final atom evaluation in Project 11, P.M04007, and
the substitution into words of P.M77216. The first three thresholds
are unchanged for the base scale. Only the outer threshold now takes
δ independently of the local degree scale.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w439130.G w439130.G.w764462
open w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w704127 w957165 v957874 w340883 v080436 w344779 v834982 w478944 w207321)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
  (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : Scale} {P : w478944}
  (hB : Nonempty (w036615 dep)) (hA : P.A = s.base.A * σ)
  (hN : P.N = s.base.N * σ) (hΔ : P.Δ = s.δ * P.N)
include hB hA hN hΔ

private theorem outer_eval : (Scale.v129527 dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.v129527 P := by
  have w741909 : MeasurableSet {ω : v080436 (w036615 dep) | ∃ β, P.A + P.Δ ≤ w340883 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => w099110 β _
  have w305633 : MeasurableSet {ω : v080436 (w036615 dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : w616971 ζ E σ (G.w816080.v036057 dep s.base 1 1) = d.w281695.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [G.w816080.v036057, w701610 d, one_mul, hN]
    congr 1
    ext ω
    simp [v957874]
  have scale : (s.base.A + s.δ * s.base.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [Scale.v129527, w689164.w148012, w224430 d hB hA, w207321.v129527, w478944.w179815,
    d.w281695.C.w391559 _ _ P.w352401 (w741909.union w305633),
    d.w281695.C.w816944 _ _ w741909 w305633]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right'
    (w081182 d.w281695.C fun β => w099110 (B := w036615 dep) β (P.A + P.Δ)).symm)
  simp only [w689164.w945229, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
    forall_const, w689164.w328088, w678253 d, cut, scale]

private theorem eval_t (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (Scale.S dep s (.t z T θ)).eval (w616971 ζ E σ) =
      d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 dep T)) 0
        ((v834982 dep T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P := by
  have weight :
      (fun β : w036615 dep => if w036615.v153197 β ∈ T then (1 : ℝ≥0) else 0) = w344779 (v834982 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [w344779, v834982, w036615.v153197, h]
  have scale : (o097893 dep T * s.base.A - θ * s.base.N) * σ = (v834982 dep T).card * P.A - θ * P.N := by
    rw [w831099, hA, hN]; ring
  simp only [Scale.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hB hA,
    outer_eval d hB hA hN hΔ, w136967 d, G.w816080.w305471, weight, scale]

private theorem eval_c (ω : ι → ℝ≥0) (γ : ℝ) :
    (Scale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (w616971 ζ E σ) =
      d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P := by
  simp only [Scale.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hB hA,
    outer_eval d hB hA hN hΔ, G.w816080.v036057, w701610 d, d.w281695.w536150, w036615.v153197, hN, mul_assoc]

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)}

theorem realize_eq (d : w704127 ζ κ (w957165 dep) X) (Y : v868193 p W.M (w957165 dep) κ)
    (hY : Y.tow207321 = d.w281695) {s : Scale} {P : w478944} {σ : ℝ} (ne : Nonempty (G.w036615 dep))
    (hA : P.A = s.base.A * σ) (hN : P.N = s.base.N * σ) (hΔ : P.Δ = s.δ * P.N) {V : Type} (y : V → ι → ℤ)
    (x : w689164 (w667447 ι V)) :
    realize s ζ X σ y x =
      (x.map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (w185648 Y.tow207321 P) := by
  unfold realize
  rw [w689164.w979088, w689164.v803917, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact eval_t d ne hA hN hΔ _ T θ
  | c ω γ => exact eval_c d ne hA hN hΔ ω γ
end
end ErdosWoods.Three.Volume
