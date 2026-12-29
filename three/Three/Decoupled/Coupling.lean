import Three.Decoupled.Direct
import Three.Decoupled.Relative
import Three.Decoupled.Trim
import Three.Decoupled.Lift
import Mathlib.Analysis.Real.Pi.Bounds
import P.M88351
import P.M72146

/-!
# Decoupled Gaussian coupling and `w122264` lattice combinators

Provides:
- `coupledStep_gen`: Gaussian-gap step inequality parameterized by `(C_gap, ε_tail, e, r)`
  instead of hardcoded `(256, (1/12)/Q^22)`.
- `PrimeLiftDec.step_coarse_sigma` and `PrimeLiftDec.step_coarse`: step inequalities at
  radius `2 * K.rowRadius 33` with shift error `5 / 6 * δ / K.w338779` (via `κ' = σ^2`).
- `PrimeLiftDec.step_fine`: decoupled fine step inequality at a mass-dependent radius yielding
  error `ε_step` (e.g. `~ 2^{-4767}`) even when `K.Q ~ 2^{205}`.
- `PrimeLiftDec.w122264` combinators (`mono_dec`, `sup_dec`, `inf_dec`, `eval_dec`, `sym_dec`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled

section GaussianCoupling
open w357961 w919496 w560912 w903466 w560388 w403962.w683092
open MeasureTheory ProbabilityTheory Set

variable {L : Type} [w694147 L]

private theorem gapTails_dec {C_gap ε_tail r : ℝ} {z : w560912 L}
    (hz : v645707 z) (hC : 0 ≤ C_gap) (hr : 0 < r)
    (small : C_gap * w225675 z ≤ r)
    (hexp : Real.exp (-(C_gap ^ 2 / 2)) ≤ ε_tail) :
    val (z.step r) ≤ ε_tail ∧ v296260 L - val (z.step (-r)) ≤ ε_tail := by
  let v := (w225675 z ^ 2).toNNReal
  set u : ℝ := C_gap ^ 2 / r
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg C_gap) hr.le
  have hd : z.v008408 = gaussianReal 0 v := hz
  rw [← w212221, ← w600026, hd]
  have hi : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) := ⟨aemeasurable_id, Measure.map_id⟩
  have hzu : w225675 z * u ≤ C_gap := by
    dsimp only [u]
    rw [← mul_div_assoc, div_le_iff₀ hr]
    calc w225675 z * C_gap ^ 2 = C_gap * (C_gap * w225675 z) := by ring
      _ ≤ C_gap * r := mul_le_mul_of_nonneg_left small hC
  have sq : (v : ℝ) * u ^ 2 ≤ C_gap ^ 2 := by
    rw [show (v : ℝ) = w225675 z ^ 2 from Real.coe_toNNReal _ (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w603083 z) hu0) hzu 2
  have p : -u * r = -(C_gap ^ 2) := by
    dsimp only [u]
    have := hr.ne'
    field_simp
  constructor
  · have t := measure_ge_le_exp_mul_mgf (X := id) r hu0
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) u)
    rw [mgf_gaussianReal hi, ← Real.exp_add, p] at t
    exact t.trans ((Real.exp_le_exp.mpr (by linarith only [sq])).trans hexp)
  · refine (measureReal_mono Iio_subset_Iic_self).trans ?_
    have t := measure_le_le_exp_mul_mgf (X := id) (-r) (neg_nonpos.mpr hu0)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-u))
    rw [mgf_gaussianReal hi, ← Real.exp_add, neg_neg, mul_neg, ← neg_mul, p, neg_sq] at t
    exact t.trans ((Real.exp_le_exp.mpr (by linarith only [sq])).trans hexp)

private theorem roundedGap_shift {x w : w560912 L} {C_gap ε_tail r δ : ℝ}
    (hg : GaussianGap w x) (hC : 0 ≤ C_gap) (hr : 0 < r) (hδ : 0 < δ)
    (small : C_gap * dist w x ≤ r)
    (hexp : Real.exp (-(C_gap ^ 2 / 2)) ≤ ε_tail) (a : ℝ) :
    rel (w.step a) (x.step (a - r - δ)) ≤ ε_tail ∧
      rel (x.step a) (w.step (a - r - δ)) ≤ ε_tail := by
  obtain ⟨z, hz, rfl⟩ := hg
  rw [dist_comm, w809199] at small
  obtain ⟨pos, neg⟩ := gapTails_dec hz hC hr small hexp
  constructor
  · have up : (x ⊞₂ z).step a ≤ x.step (a - r - δ) ⊔ z.step r := by
      rw [w823686]
      refine iInf₂_le_of_le (a - δ) (show a - δ ∈ Iio a from sub_lt_self _ hδ) ?_
      refine iSup_le fun b => ?_
      rcases le_total (a - r - δ) b with t | t
      · exact inf_le_left.trans ((x.anti t).trans le_sup_left)
      · exact inf_le_right.trans ((z.anti (by linarith only [t])).trans le_sup_right)
    have h := w560912.w472769 (sup_le up le_sup_left)
    have h₀ := w560912.w472769 (show (⊥ : L) ≤ x.step (a - r - δ) ⊓ z.step r from bot_le)
    rw [w694147.val_bot] at h₀
    unfold rel
    linarith only [h, h₀, pos, w391512 ((x ⊞₂ z).step a) (x.step (a - r - δ)),
      w391512 (x.step (a - r - δ)) (z.step r)]
  · have le : x.step a ⊓ z.step (-r) ≤ x.step a ⊓ (x ⊞₂ z).step (a - r - δ) :=
      le_inf inf_le_left ((w570824 _ _ _ _).trans ((x ⊞₂ z).anti (by linarith only [hδ])))
    have h₁ := w560912.w472769 (le_top : x.step a ⊔ z.step (-r) ≤ (⊤ : L))
    unfold rel
    unfold v296260 at neg
    linarith only [w560912.w472769 le, h₁, neg, w391512 (x.step a) (z.step (-r))]

theorem coupledStep_trim {x y w : w560912 L} {v : ℝ≥0} {C_gap ε_tail e r δ : ℝ} (b : ℝ)
    (hv : 0 < v) (hC : 0 ≤ C_gap) (hr : 0 < r) (hδ : 0 < δ)
    (law : w.v008408 = gaussianReal 0 v)
    (hg : GaussianGap w x) (hy : dist y x ≤ e) (small : C_gap * dist w x ≤ r)
    (hexp : Real.exp (-(C_gap ^ 2 / 2)) ≤ ε_tail) :
    v560712 (y.step b) (w.step b) ≤
      (e / δ) ^ 2 + 2 * ε_tail + 2 * (r + 6694 / 10000 * δ) / Real.sqrt (2 * Real.pi * v) := by
  let σ := Real.sqrt (2 * Real.pi * v)
  have hσ : 0 < σ := by unfold σ; positivity
  have fee := crossingWindow x y (b:=b) (D:=v560712 (y.step b) (w.step b))
    (B:=2 * ε_tail + 2 * r / σ) (U:=2 * (1001 / 1000) / σ) hδ hy
  refine le_trans (fee ?_) ?_
  · intro δ hδ'
    have hδ : 0 < δ := hδ'
    have density : ∀ a : ℝ, rel (w.step (a - (r + 1001 / 1000 * δ))) (w.step a) ≤
        (r + 1001 / 1000 * δ) / Real.sqrt (2 * Real.pi * v) := by
      intro a
      have hnorm := w057476 L w v hv law
      rw [rel, inf_eq_right.2 (w.anti (by linarith)), hnorm, hnorm, mul_comm _ (v : ℝ),
        Real.sqrt_mul v.coe_nonneg]
      have h := w628358 (Real.sqrt v) (a - (r + 1001 / 1000 * δ)) a (Real.sqrt_pos.2 (by exact_mod_cast hv))
      rw [show a - (r + 1001 / 1000 * δ) - a = -(r + 1001 / 1000 * δ) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < r + 1001 / 1000 * δ)] at h
      exact (le_abs_self _).trans h
    have tiny : 0 < δ / 1000 := by positivity
    have forward := (w668624 (y.step b) (x.step (b - δ)) _).trans
      (add_le_add (le_refl (rel (y.step b) (x.step (b - δ)))) (roundedGap_shift hg hC hr tiny small hexp (b - δ)).2)
    rw [show b - δ - r - δ / 1000 = b - (r + 1001 / 1000 * δ) by ring] at forward
    have left := (w668624 _ (w.step (b - (r + 1001 / 1000 * δ))) _).trans (add_le_add forward (density b))
    have reverse := (w668624 _ (x.step (b + (r + 1001 / 1000 * δ) - r - δ / 1000)) _).trans
      (add_le_add (roundedGap_shift hg hC hr tiny small hexp (b + (r + 1001 / 1000 * δ))).1
        (le_refl (rel (x.step (b + (r + 1001 / 1000 * δ) - r - δ / 1000)) (y.step (b + (r + 1001 / 1000 * δ) - r - δ / 1000 - δ)))))
    rw [show b + (r + 1001 / 1000 * δ) - r - δ / 1000 - δ = b by ring] at reverse
    have right := (w668624 _ (w.step (b + (r + 1001 / 1000 * δ))) _).trans
      (add_le_add (density (b + (r + 1001 / 1000 * δ))) reverse)
    rw [show b + (r + 1001 / 1000 * δ) - r - δ / 1000 = b + δ by ring, add_sub_cancel_right] at right
    rw [w189959]
    have h := add_le_add left right
    refine h.trans (le_of_eq ?_)
    unfold σ
    ring
  · have hδ' : (1001 / 1000 : ℝ) * (668664 / 1000000 * δ) ≤ 6694 / 10000 * δ := by
      linarith
    have h := div_le_div_of_nonneg_right hδ' hσ.le
    unfold σ at *
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]

theorem coupledStep_shift {x y w : w560912 L} {v : ℝ≥0} {C_gap ε_tail e r δ : ℝ} (b : ℝ)
    (hv : 0 < v) (hC : 0 ≤ C_gap) (hr : 0 < r) (hδ : 0 < δ)
    (law : w.v008408 = gaussianReal 0 v)
    (hg : GaussianGap w x) (hy : dist y x ≤ e) (small : C_gap * dist w x ≤ r)
    (hexp : Real.exp (-(C_gap ^ 2 / 2)) ≤ ε_tail) :
    v560712 (y.step b) (w.step b) ≤
      2 * (e / δ) ^ 2 + 2 * ε_tail + 2 * (r + 1001 / 1000 * δ) / Real.sqrt (2 * Real.pi * v) := by
  refine (coupledStep_trim b hv hC hr hδ law hg hy small hexp).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) (div_le_div_of_nonneg_right ?_ (by positivity))
  · linarith [sq_nonneg (e / δ)]
  · linarith

theorem coupledStep_gen {x y w : w560912 L} {v : ℝ≥0} {C_gap ε_tail e r : ℝ} (b : ℝ)
    (hv : 0 < v) (hC : 0 ≤ C_gap) (hr : 0 < r)
    (law : w.v008408 = gaussianReal 0 v)
    (hg : GaussianGap w x) (hy : dist y x ≤ e) (small : C_gap * dist w x ≤ r)
    (hexp : Real.exp (-(C_gap ^ 2 / 2)) ≤ ε_tail) :
    v560712 (y.step b) (w.step b) ≤
      2 * (e / r) ^ 2 + 2 * ε_tail + 2 * (3 * r) / Real.sqrt (2 * Real.pi * v) := by
  refine (coupledStep_shift b hv hC hr hr law hg hy small hexp).trans ?_
  gcongr
  linarith

end GaussianCoupling

section LiftCoupling
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

def CoupledFrame {A : v746865} {d : v622112 A} (K : w444176 d 2) : Prop :=
  ∀ P ∈ K.level.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ 2)) (wt : σ × Fin 2 → ℝ≥0),
    w369767 (fun ω α => E α ω) →
    w560388.GaussianGap (K.level.w530544 P E wt) (K.level.w515110 P E wt)


private theorem unit_shift_eq {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (w892880 : ι → ℕ) (z : ι → ℤ)
    (E : w536022 dep → w131897 → ZMod N) :
    w900112 q w892880 z E = fun α ω =>
      ((if α.2 then hq.unit ^ w892880 (G.w036615.v153197 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.w182713 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [w900112, G.w182713, G.v099498]

private theorem step_val_diff {L : Type*} [w694147 L] (w : w560912 L) (x x' : ℝ) :
    w919496.v560712 (w.step x) (w.step x') ≤
      |w919496.val (w.step x) - w919496.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [w919496.w640794, w919496.w217093 (w.anti h)]; exact le_abs_self _
  · rw [w919496.w217093 (w.anti h), abs_sub_comm]; exact le_abs_self _

private theorem gram_lower {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hs : w554842 K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : w036615 dep → ℝ≥0} (hw : w092124 s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
      v376252 (w536022 dep) 2 κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := 2) dep s t x : ℝ) *
      v376252 (w536022 dep) 2 κ x y * G.wt dep s t y := fun x y => by
    have : 0 ≤ v376252 (w536022 dep) 2 κ x y := by unfold v376252; split_ifs <;> positivity
    positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.w838611 (fun l => (hs.w036579 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : w536022 dep × Fin 2, 1 / 2 ≤ G.wt (n := 2) dep s t x₀ ∧
      κ ≤ v376252 (w536022 dep) 2 κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ v376252 (w536022 dep) 2 κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [v376252]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _)
      (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := 2) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

private theorem gram_lower_tight {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hs : w554842 K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : w036615 dep → ℝ≥0} (hone : ∃ β, 1 ≤ s β ∨ 1 ≤ t β) :
    κ ≤ ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
      v376252 (w536022 dep) 2 κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := 2) dep s t x : ℝ) *
      v376252 (w536022 dep) 2 κ x y * G.wt dep s t y := fun x y => by
    have : 0 ≤ v376252 (w536022 dep) 2 κ x y := by unfold v376252; split_ifs <;> positivity
    positivity
  obtain ⟨β, hβ⟩ := hone
  have hj := G.w838611 (fun l => (hs.w036579 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : w536022 dep × Fin 2, 1 ≤ G.wt (n := 2) dep s t x₀ ∧
      κ ≤ v376252 (w536022 dep) 2 κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ v376252 (w536022 dep) 2 κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [v376252]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _)
      (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ x₀))
  have hx : (1 : ℝ) ≤ G.wt (n := 2) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx zero_le_one (by linarith)]

open Classical in
/-- Five double-depth atoms have reciprocal weight one half. Applying
Cauchy with the diagonal of the Gram form leaves 11 + 5/2 degrees of
freedom on either side, or at most two for a paired singleton. -/
def rowNorm {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (s t : w036615 dep → ℝ≥0) : ℝ :=
  if Charts.BoxRow s t then 1415/1000 else 3675/1000

lemma one_le_rowNorm {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (s t : w036615 dep → ℝ≥0) :
    1 ≤ rowNorm s t := by unfold rowNorm; split <;> norm_num

private theorem gram_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} (h16 : Fintype.card (w036615 dep) ≤ 16)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) = 5)
    {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : w036615 dep → ℝ≥0} (hd : Charts.DisjWeight s t) :
    κ * (∑ x, (G.wt (n := 2) dep s t x : ℝ)) ^ 2 ≤
      rowNorm s t ^ 2 * ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
        v376252 (w536022 dep) 2 κ x y * G.wt dep s t y := by
  let r := fun (β : w036615 dep) => if G.w036615.v879376 β = 1 then (1:ℝ)/2 else 1
  have hr : ∑ β, r β ≤ 27 / 2 := by
    have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
    have hcnt : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℝ) = 5 := by
      exact_mod_cast h5
    have e : ∑ β, r β = ∑ β : w036615 dep,
        (1 - (if G.w036615.v879376 β = 1 then 1 else 0 : ℝ)/2) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold r; split_ifs <;> norm_num
    rw [e, Finset.sum_sub_distrib, ← Finset.sum_div, hcnt, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  let f := fun i => (G.wt (n := 2) dep s t i : ℝ)
  let c := fun i : w536022 dep × Fin 2 => ((i.2:ℕ):ℝ) + 1
  let g := fun i => if f i = 0 then (0:ℝ) else 1 / Real.sqrt (c i)
  have cp (i) : 0 < c i := by unfold c; positivity
  have gs (i) : g i ^ 2 = if f i = 0 then 0 else 1 / c i := by
    dsimp only [g]
    split_ifs
    · simp
    rw [div_pow, one_pow, Real.sq_sqrt (cp i).le]
  have row (β : w036615 dep) (b : Bool) :
      (∑ j, g ((β,b),j) ^ 2) ≤ if (if b then t β else s β) = 0 then 0 else r β := by
    simp only [Fin.sum_univ_two, gs, f, G.wt, c, r, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, NNReal.coe_eq_zero]
    by_cases a : G.w036615.v879376 β = 1
    · simp [a, one_add_one_eq_two]
    by_cases e : G.w036615.v879376 β = 0
    · simp [e]
    simp [a, Ne.symm a, Ne.symm e]
    split_ifs <;> norm_num
  have hfull : ∑ i, g i ^ 2 ≤ 27 / 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rcases hd with e | e | ⟨β, he, he'⟩
    · refine le_trans (Finset.sum_le_sum fun β _ => ?_) hr
      rw [Fintype.sum_bool]
      refine (add_le_add (row β true) (row β false)).trans ?_
      simp [e]; unfold r; split_ifs <;> norm_num
    · refine le_trans (Finset.sum_le_sum fun β _ => ?_) hr
      rw [Fintype.sum_bool]
      refine (add_le_add (row β true) (row β false)).trans ?_
      simp [e]; unfold r; split_ifs <;> norm_num
    · refine le_trans (b := ∑ γ, if γ = β then (2:ℝ) else 0)
        (Finset.sum_le_sum fun γ _ => ?_) (by simp; norm_num)
      rw [Fintype.sum_bool]
      refine (add_le_add (row γ true) (row γ false)).trans ?_
      by_cases eq : γ = β
      · simp [eq,he,he',r]; split_ifs <;> norm_num
      · simp [eq,he,he']
  have hsum : ∑ i, g i ^ 2 ≤ rowNorm s t ^ 2 := by
    unfold rowNorm
    split
    · next h =>
      obtain ⟨β, hb, ha⟩ := h
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine le_trans (b := ∑ γ, if γ = β then (2:ℝ) else 0)
        (Finset.sum_le_sum fun γ _ => ?_) (by simp; norm_num)
      rw [Fintype.sum_bool]
      refine (add_le_add (row γ true) (row γ false)).trans ?_
      by_cases eq : γ = β
      · rcases ha with ha|ha <;> simp [eq,hb,ha,r] <;> split_ifs <;> norm_num
      · rcases ha with ha|ha <;> simp [eq,hb,ha]
    · exact hfull.trans (by norm_num)
  let u := fun i => f i * Real.sqrt (c i)
  have he : ∑ i, g i * u i = ∑ i, f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [u,g]
    split_ifs with h
    · simp [h]
    have hcp := Real.sqrt_pos.mpr (cp i)
    field_simp
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g u
  rw [he] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hsum
    (Finset.sum_nonneg fun i _ => sq_nonneg (u i)))
  refine le_trans (mul_le_mul_of_nonneg_left hc' hκ) ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hnn : ∀ j, 0 ≤ f i * v376252 (w536022 dep) 2 κ i j * f j := fun j => by
    have : 0 ≤ v376252 (w536022 dep) 2 κ i j := by unfold v376252; split_ifs <;> positivity
    unfold f
    positivity
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  unfold u
  rw [mul_pow, Real.sq_sqrt (cp i).le]
  simp only [v376252, ite_true, min_self, c, f]
  exact le_of_eq (by ring)

private theorem sup_dist_le {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊔ a') (b ⊔ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w919496.w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w919496.w886451 a b a']

private theorem inf_dist_le {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊓ a') (b ⊓ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w919496.w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w919496.w899867 a b a']

private theorem inter_prime_budget {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have w155540 := h.w473987 (i := 9) (j := 20) (by norm_num)
  have hQ := h.w108856 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.w837146
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.w456622.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.w578368, h.w108856 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace PrimeLiftDec
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine : ℕ}

theorem w122264.mono_dec {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K)
    {T : A.M.Sub Unit} {U : w539527 A 2 (w536022 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.w122264 T U ϱ c) (hϱ : ϱ ≤ ϱ') (hc : c ≤ c') :
    a.w122264 T U ϱ' c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := w464206
  obtain ⟨w909964, w277076, w377402⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨w909964, w277076.trans (mul_le_mul_of_nonneg_right hc' h.w578368.le),
    hmono K.level _ _ _ _ w377402 (mul_le_mul_of_nonneg_right hc' h.w837146)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hϱ⟩⟩

theorem w122264.join_meet_dec {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K)
    {T T' : A.M.Sub Unit} {U U' : w539527 A 2 (w536022 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.w122264 T U ϱ c) (hT' : a.w122264 T' U' ϱ' c') (hc : c + c' ≤ K.Q ^ 9) :
    a.w122264 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.w122264 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := w464206
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := w683092.w658903
  obtain ⟨w909964, w277076, w377402⟩ := hT
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨-, hi, w106306, w288196⟩ := hI A d T T' w909964 w373508
  have hD := h.w578368
  have w799057 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.w640768 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.w640768 P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.w640768 P T T' :=
      (w357961.w927660.w249673 d w909964 w373508).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold w683092.w945147 at hi
    simp only [mul_comm (A.w640768 _ T T')]
    linarith
  have w542968 := hsum K.level (fun P => A.w640768 P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.w108856 60; positivity) w799057
  have w001837 := hand K.level _ _ _ _ (hand K.level _ _ _ _ w377402 w096893) w542968
  have w725415 : (c : ℝ) * K.μ + c' * K.μ +
      2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [inter_prime_budget h hc]
  refine ⟨⟨v746865.w842092 w909964 w373508, ?_, hmono K.level _ _ _ _ w001837 w725415
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨v746865.w067405 w909964 w373508, ?_, hmono K.level _ _ _ _ w001837 w725415
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' w909964 w373508).1,
      sup_dist_le (A.red P T) (A.red P T') (U P E) (U' P E),
      w919496.w654087 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' w909964 w373508).2,
      inf_dist_le (A.red P T) (A.red P T') (U P E) (U' P E),
      w919496.w654087 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem w122264.eval_rows {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K)
    {α : Type} (f : α → A.M.Sub Unit) (U : α → w539527 A 2 (w536022 dep))
    (ϱ : α → ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w122264 (f i) (U i) (ϱ i) c)
    (hw : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w122264 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (Charts.leafMass ϱ x + ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60))
      (w756867 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact w122264.mono_dec h hx (by simp [w756867,Charts.leafMass_atom]) (by simp [w756867])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 y)
    change (w756867 x + w756867 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).join_meet_dec h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono_dec h (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono_dec h (le_of_eq ?_) (le_of_eq ?_)
    · simp only [w756867,Charts.leafMass,Charts.supLeaves,List.map_append,List.sum_append]; push_cast; ring
    · simp only [w756867]; rw [add_mul]; omega

private theorem w122264.eval_aux_dec {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K)
    {α : Type} (f : α → A.M.Sub Unit) (U : α → w539527 A 2 (w536022 dep))
    (ϱ : ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w122264 (f i) (U i) ϱ c)
    (hw : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w122264 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (w756867 x * ϱ + ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60))
      (w756867 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact w122264.mono_dec h hx (by simp [w756867]) (by simp [w756867])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 y)
    change (w756867 x + w756867 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).join_meet_dec h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono_dec h (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono_dec h (le_of_eq ?_) (le_of_eq ?_)
    · simp only [w756867]; push_cast; ring
    · simp only [w756867]; rw [add_mul]; omega

theorem w122264.eval_dec {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K)
    {α : Type} (f : α → A.M.Sub Unit) (U : α → w539527 A 2 (w536022 dep))
    (ϱ : ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w122264 (f i) (U i) ϱ c)
    (hw : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w122264 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (w756867 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1)) := by
  refine (w122264.eval_aux_dec h f U ϱ c x hx hw).mono_dec h ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ w756867 x := by exact_mod_cast w560388.w779380.w548518 x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := div_nonneg zero_le_one (h.w108856 60).le
  nlinarith

/-- Compare the reduced subobjects before estimating the two lattice defects.
Each radius of approximation is then charged only once. -/
theorem w122264.sym_dec {a : PrimeLiftDec K dep τ k_sym k_sym_fine} (h : ValidBase K) (hs : w554842 K dep τ)
    {T T' : A.M.Sub Unit} {U : w539527 A 2 (w536022 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.w122264 T U ϱ c) (hT' : a.w122264 T' U ϱ' c') (hc : c + c' ≤ K.Q ^ 9) :
    w919496.v560712 T T' ≤ ϱ + ϱ' + 2 * (1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := w464206
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := w683092.w658903
  obtain ⟨w909964, w277076, w377402⟩ := hT
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨-, hi, w106306, w288196⟩ := hI A d T T' w909964 w373508
  have hD := h.w578368
  have w799057 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.w640768 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.w640768 P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.w640768 P T T' :=
      (w357961.w927660.w249673 d w909964 w373508).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold w683092.w945147 at hi
    simp only [mul_comm (A.w640768 _ T T')]
    linarith
  have w542968 := hsum K.level (fun P => A.w640768 P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.w108856 60; positivity) w799057
  have w001837 := hand K.level _ _ _ _ (hand K.level _ _ _ _ w377402 w096893) w542968
  have w725415 : (c : ℝ) * K.μ + c' * K.μ +
      2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [inter_prime_budget h hc]
  obtain ⟨B₁, hB, h₁⟩ := w001837
  have hB₁ := hB.trans w725415
  obtain ⟨B₃, w028606, h₃⟩ := (h.frame_good (Z' := a.frame) 1 a.w024166
    (fun α => (a.size α).2) (h.card_bounds hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    w776761
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.w811410 (i := 9) (j := 60) (by norm_num)
    have := h.w037240 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, w755951, w982678⟩ : ∃ P ∈ K.level.w473136, P ∉ B₁ ∪ B₃ := by
    by_contra! w713276
    have hcard : (K.level.w473136.card : ℝ) ≤ B₁.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => w713276 P hP).trans
        (Finset.card_union_le _ _)
      exact_mod_cast this
    linarith [h.w654594, h.w837146, mul_le_mul_of_nonneg_right h2 h.w837146]
  obtain ⟨E, hE⟩ := h₃ P w755951 fun hB => w982678 (by simp [hB])
  have w745764 := hmono ((P : ℕ) ^ 2) a.frame E (10 * K.π) (90 * K.π) hE
    (by linarith [h.w987722.1])
  have hp := h₁ P w755951 (fun hB => w982678 (by simp [hB]))
  have hr := hR A d P T T' w909964 w373508
  have hd₁ := w919496.w318761 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T')
  have hd₂ := w919496.w318761 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T')
  rw [show w919496.val (A.red P (T ⊔ T')) = w919496.val (T ⊔ T') from A.w884336 P _,
    abs_le] at hd₁
  rw [show w919496.val (A.red P (T ⊓ T')) = w919496.val (T ⊓ T') from A.w884336 P _,
    abs_le] at hd₂
  have hdist := w919496.w654087 (A.red P T) (U P E) (A.red P T')
  rw [w919496.w640794 (U P E)] at hdist
  have hu := hdist.trans (add_le_add (hp.1.1.2 E w745764) (hp.1.2.2 E w745764))
  unfold w919496.v560712 at hu ⊢
  linarith only [hu, hd₁.2, hd₂.1, hr.1, hr.2, hp.2]

/-- For a row of large Gram norm, measure the shift against that norm.
The unit coordinate gives a lower bound for the other rows. -/
theorem step_coarse_scaled (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (hs : w554842 K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N)
    (hw : w092124 s t) (htight : Charts.TightWeight s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y
      (N * (2 * K.rowRadius 33)) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ)
    {U : ℝ} (hU : 0 < U)
    (hub : U ≤ max 1 (w982958.w530450 K.level (G.wt (n:=2) dep s t) 0 / K.w338779)) :
    a.w122264 (y.step l) (a.w696550 z s t b)
      (1 / (K.Q : ℝ) ^ 22 + 2 / 5 * δ / (U * K.w338779)) (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := w776761
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w690640, w788802, -, w751008⟩ := w683092.w658903
  obtain ⟨w506021, B, hB, hT⟩ := hy
  obtain ⟨w040182, w795580⟩ := h.rank_step w506021 l
  have w605702 := h.w355061
  have hσ_pos := h.w604020
  refine ⟨w040182, ?_, insert a.q B, ?_, fun P hP w982678 => ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := h.w473987 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.w144903.trans h.low.2.2.1)
    push_cast at w795580 ⊢; linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.w284973]
  rw [Finset.mem_insert, not_or] at w982678
  refine ⟨w982678.1, fun E hE => ?_⟩
  set E' : w536022 dep → w131897 → ZMod ((P : ℕ) ^ 2) :=
    fun α ω => G.w182713 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ 2))) (fun α => E α ω) α
  have w745764 : w239044 ((P : ℕ) ^ 2) (G.v099498 dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.v099498 dep z a.frame)
      (G.w182713 fun l => (z l : ZMod ((P : ℕ) ^ 2))) hE (G.w855414 _) fun ω => by
        funext ⟨β, b'⟩; cases b' <;> simp [G.w182713, G.v099498]
  have hdy : dist (A.w420401 P y) (K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤
      N * (2 * K.rowRadius 33) :=
    hT P hP w982678.2 E' (by exact_mod_cast w745764)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => w982678.1 (Subtype.ext e.symm)
  have w062544 : w369767 fun ω α => w900112 (a.q : ℕ) a.w734448 z E α ω :=
    w564372 _ z E hq hE.1
  have hunit : K.level.w515110 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t) =
      K.level.w515110 P E' (G.wt dep s t) := by
    rw [unit_shift_eq hq]
    exact K.level.w934632 P hP E' _ _ w745764.1
  set w := K.level.w530544 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t)
  have w752278 : dist w (K.level.w515110 P E' (G.wt dep s t)) ≤
      K.level.w199728 * ∑ x, (G.wt (n := 2) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.w716270 P hP _ _ w062544
  have w595136 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have w128625 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with w132041
  have hzs : K.level.w515110 P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.w026591 P hP).smul E' _ _ w745764.1, inv_smul_smul₀ w128625.ne']
  have w110546 : dist (A.w420401 P y') (K.level.w515110 P E' (G.wt dep s t)) ≤
      2 * K.rowRadius 33 := by
    rw [hzs, w132041, v746865.w817772, w903466.v039638]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.w420401 P y) (K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * (2 * K.rowRadius 33)) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = 2 * K.rowRadius 33 := by push_cast; field_simp
  set e := (2 * K.rowRadius 33) + K.level.w199728 * ∑ x, (G.wt (n := 2) dep s t x : ℝ)
    with w768611
  have w469865 : dist (A.w420401 P y') w ≤ e := by
    linarith [dist_triangle (A.w420401 P y') (K.level.w515110 P E' (G.wt dep s t)) w,
      dist_comm w (K.level.w515110 P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal :=
    hex.normal _ _ w062544
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  obtain ⟨hκ₁, hκ₂, -⟩ := h.w001460
  have hσ_v : K.w338779 ^ 2 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have w156420 : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
        v376252 (w536022 dep) 2 K.level.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact hz.gram _ _ _ w062544
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420, ← h.w877700]
    exact gram_lower_tight hs (sq_nonneg _) htight.2
  have w573381 : K.w014017 ^ 2 / 3 ≤ (v : ℝ) := by
    have : K.w014017 ^ 2 / 3 ≤ K.w338779 ^ 2 := by
      rw [h.w877700]; nlinarith [hκ₁, hκ₂, sq_nonneg K.w014017]
    linarith
  have w961853 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) w573381
  have w598398 : 0 < v := by exact_mod_cast w961853
  have hsq : K.w014017 / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul w961853.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have w227713 : K.w014017 / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul w961853.le]
  have hU_v : (U * K.w338779)^2 ≤ (v : ℝ) := by
    rcases le_max_iff.mp hub with hu | hu
    · refine le_trans ?_ hσ_v
      exact pow_le_pow_left₀ (mul_pos hU hσ_pos).le (mul_le_of_le_one_left hσ_pos.le hu) 2
    have hu' := (le_div_iff₀ hσ_pos).mp hu
    rw [← Real.le_sqrt (mul_pos hU hσ_pos).le w961853.le]
    refine hu'.trans (Real.sqrt_le_sqrt ?_)
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have he : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
        v376252 (w536022 dep) 2 K.level.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact hz.gram _ _ _ w062544
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), he]
    unfold w982958.w028521
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    unfold v376252
    split_ifs
    · exact mul_le_mul_of_nonneg_left hκ₂ (by positivity)
    · exact le_rfl
  have hsq_σ : 5 / 2 * (U * K.w338779) ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul w961853.le]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (U * K.w338779) ^ 2 * (25 / 4 : ℝ) ≤ (v : ℝ) * (2 * Real.pi) :=
      mul_le_mul hU_v (by linarith [Real.pi_gt_d4]) (by norm_num) w961853.le
    nlinarith
  have w424931 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [w132041, w560912.w927538 (inv_ne_zero w128625.ne')]
    congr 1; push_cast; field_simp
  have hr : 0 < K.w717789 22 / 6 := div_pos (h.w978070 _) (by norm_num)
  have hR := w751008 A P y' w v e (K.w717789 22 / 6) ((l : ℝ) / N) w598398 hr hnorm w469865
  rw [w424931] at hR
  have hshift : w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) ≤
      2 / 5 * δ / (U * K.w338779) := by
    refine (step_val_diff w _ _).trans ?_
    rw [w788802 _ w v w598398 hnorm, w788802 _ w v w598398 hnorm]
    refine (w690640 _ _ _ (Real.sqrt_pos.2 w961853)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq_σ) (mul_pos hU hσ_pos)]
    nlinarith [mul_le_mul_of_nonneg_left hsq_σ hδ, mul_le_mul_of_nonneg_right hl (mul_pos hU hσ_pos).le]
  have w062432 : 2 * (K.w717789 22 / 6) / Real.sqrt (2 * Real.pi * v) ≤
      (2 / 3) / (K.Q : ℝ) ^ 22 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 22)]
    have := h.w257874 (a := 22) (i := 0) (j := 22) rfl
    rw [w444176.w346492] at this
    linarith only [this, w227713]
  have direct : w919496.v560712 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) ≤
      1 / (K.Q : ℝ) ^ 22 := by
    rcases h.w598881.2 with basic | ⟨fine, upper, coupling⟩
    · have he : 15 * e ≤ K.w717789 33 := by
        have w749115 := label_mass hs s t hw.1
        have w264636 : 480 * K.rowRadius 33 ≤ K.w717789 33 := by
          unfold w444176.rowRadius; linarith only [h.w978070 33]
        have := mul_le_mul_of_nonneg_left w749115 h.w598881.1
        rw [w768611]
        linarith only [this, w264636, basic, (h.w978070 33).le]
      have w502249 : e / (K.w717789 22 / 6) ≤ (2 / 5) / (K.Q : ℝ) ^ 11 := by
        rw [div_le_div_iff₀ hr (h.w108856 11)]
        have := h.w257874 (a := 11) (i := 22) (j := 33) rfl
        linarith only [this, (h.w978070 22).le, mul_le_mul_of_nonneg_right he (h.w108856 11).le]
      have w886000 : 2 * (e / (K.w717789 22 / 6)) ^ 2 ≤ (1 / 3) / (K.Q : ℝ) ^ 22 := by
        have he0 : 0 ≤ e / (K.w717789 22 / 6) := div_nonneg (dist_nonneg.trans w469865) hr.le
        have h1 := pow_le_pow_left₀ he0 w502249 2
        refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
        rw [div_pow, ← pow_mul, show 11 * 2 = (22 : ℕ) by decide, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) (h.w108856 22).le
      refine hR.trans ((add_le_add w886000 w062432).trans ?_)
      rw [← add_div]; exact le_of_eq (by ring)
    · have hr' : 0 < K.w717789 22 / 18 := div_pos (h.w978070 _) (by norm_num)
      have gap : w560388.GaussianGap w (K.level.w515110 P E' (G.wt dep s t)) := by
        rw [← hunit]; exact coupling P hP _ _ w062544
      have hq' : 0 < (K.Q : ℝ) ∧ (K.Q : ℝ) ≤ 2 ^ 960 :=
        ⟨h.w955518, by exact_mod_cast upper⟩
      have small : 256 * dist w (K.level.w515110 P E' (G.wt dep s t)) ≤
          K.w717789 22 / 18 := by
        have bound := w752278.trans (mul_le_mul_of_nonneg_left (label_mass hs s t hw.1) h.w598881.1)
        linarith only [bound, fine]
      have hstep := w683092.coupledStep ((l : ℝ) / N) w598398 hr' hq' hnorm gap w110546 small
      change w919496.v560712 (A.red P (y'.step ((l : ℝ) / N))) (w.step ((l : ℝ) / N)) ≤ _ at hstep
      rw [w424931, show 3 * (K.w717789 22 / 18) = K.w717789 22 / 6 by ring] at hstep
      have rat : (2 * K.rowRadius 33) / (K.w717789 22 / 18) ≤ (1 / 4) / (K.Q : ℝ) ^ 11 := by
        rw [div_le_div_iff₀ hr' (h.w108856 11)]
        have d := h.w257874 (a := 11) (i := 22) (j := 33) rfl
        unfold w444176.rowRadius
        rw [show 2 * (K.w717789 33 / 512) * (K.Q : ℝ) ^ 11 =
          ((K.Q : ℝ) ^ 11 * K.w717789 33) / 256 by ring, d]
        linarith only [h.w978070 22]
      have c0 := pow_le_pow_left₀
        (div_nonneg (mul_nonneg (by norm_num) (h.radius_pos 33).le) hr'.le) rat 2
      rw [div_pow ((1 : ℝ) / 4), ← pow_mul, show 11 * 2 = (22 : ℕ) by decide] at c0
      refine hstep.trans ?_
      have fee : 2 * (((1 : ℝ) / 4) ^ 2 / (K.Q : ℝ) ^ 22) + 2 * ((1 / 12) / (K.Q : ℝ) ^ 22) +
          (2 / 3) / (K.Q : ℝ) ^ 22 ≤ 1 / (K.Q : ℝ) ^ 22 := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (h.w108856 22).le
      exact le_trans (by linarith only [c0, w062432] :
        2 * ((2 * K.rowRadius 33) / (K.w717789 22 / 18)) ^ 2 +
          2 * ((1 / 12) / (K.Q : ℝ) ^ 22) +
          2 * (K.w717789 22 / 6) / Real.sqrt (2 * Real.pi * v) ≤ _) fee
  exact (w919496.w654087 _ (w.step ((l : ℝ) / N)) _).trans (add_le_add direct hshift)

theorem step_coarse_sigma (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (hs : w554842 K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N)
    (hw : w092124 s t) (htight : Charts.TightWeight s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y
      (N * (2 * K.rowRadius 33)) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.w122264 (y.step l) (a.w696550 z s t b)
      (1 / (K.Q : ℝ) ^ 22 + 2 / 5 * δ / K.w338779) (c + 2) := by
  simpa only [one_mul] using
    a.step_coarse_scaled h hs N c z s t y l b δ hN hw htight hy hl zero_lt_one (le_max_left _ _)

theorem step_coarse (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (hs : w554842 K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N)
    (hw : w092124 s t) (htight : Charts.TightWeight s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y
      (N * (2 * K.rowRadius 33)) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.w122264 (y.step l) (a.w696550 z s t b)
      (1 / (K.Q : ℝ) ^ 22 + 2 * δ / K.w014017) (c + 2) := by
  refine (a.step_coarse_sigma h hs N c z s t y l b δ hN hw htight hy hl).mono_dec h ?_ le_rfl
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
  have hσL := h.w797536.1
  have h1 : 2 / 5 * δ / K.w338779 ≤ 2 * δ / K.w014017 := by
    rw [div_le_div_iff₀ h.w604020 h.w355061]
    have hm : δ * (57 / 100 * K.w014017) ≤ δ * K.w338779 := mul_le_mul_of_nonneg_left hσL hδ
    have hnn : 0 ≤ δ * K.w014017 := mul_nonneg hδ h.w355061.le
    nlinarith
  linarith

theorem step_fine (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (_hcoup : CoupledFrame K)
    {C_gap e_small ε_step : ℝ}
    (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ)
    (_hw : w092124 s t) (htight : Charts.TightWeight s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) (G.wt dep s t) y
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 90 1)
    (hC : 285 / 10 ≤ C_gap) (hε : 0 < ε_step)
    (hsmall : RelativeGap K C_gap ε_step)
    (hε₀ : ε_step ≤ 1 / 100)
    (herr : (3675 / 1000 * e_small / (6780 / 10000 * K.w014017 * ε_step)) ^ 2 ≤ ε_step / 3) :
    a.w122264 (y.step l) (a.w696550 z s t l) (Charts.rowCost s t * ε_step) 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := w776761
  obtain ⟨w506021, B, hB, hT⟩ := hy
  obtain ⟨w040182, w795580⟩ := h.rank_step w506021 l
  have hL := h.w355061
  refine ⟨w040182, ?_, insert a.q B, ?_, fun P hP w982678 => ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := h.w473987 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.w144903.trans h.low.2.2.1)
    push_cast at w795580 ⊢; linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ 1 * K.μ + 1 := by push_cast at hB; linarith
      _ ≤ ((3 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.w284973]
  rw [Finset.mem_insert, not_or] at w982678
  refine ⟨w982678.1, fun E hE => ?_⟩
  set E' : w536022 dep → w131897 → ZMod ((P : ℕ) ^ 2) :=
    fun α ω => G.w182713 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ 2))) (fun α => E α ω) α
  have w745764 : w239044 ((P : ℕ) ^ 2) (G.v099498 dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.v099498 dep z a.frame)
      (G.w182713 fun l => (z l : ZMod ((P : ℕ) ^ 2))) hE (G.w855414 _) fun ω => by
        funext ⟨β, b'⟩; cases b' <;> simp [G.w182713, G.v099498]
  have hdy : dist (A.w420401 P y) (K.level.w515110 P E' (G.wt dep s t)) ≤
      e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ)) :=
    hT P hP w982678.2 E' (by exact_mod_cast w745764)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => w982678.1 (Subtype.ext e.symm)
  have w062544 : w369767 fun ω α => w900112 (a.q : ℕ) a.w734448 z E α ω :=
    w564372 _ z E hq hE.1
  have hunit : K.level.w515110 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t) =
      K.level.w515110 P E' (G.wt dep s t) := by
    rw [unit_shift_eq hq]
    exact K.level.w934632 P hP E' _ _ w745764.1
  set w := K.level.w530544 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t)
  have hex := K.level.isExact P hP
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal :=
    hex.normal _ _ w062544
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  obtain ⟨hκ₁, hκ₂, -⟩ := h.w001460
  have w573381 : 3749 / 10000 * K.w014017 ^ 2 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have w156420 : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
        v376252 (w536022 dep) 2 K.level.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]; exact hz.gram _ _ _ w062544
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420]
    linarith [gram_lower_tight hs (K.level.w963999.trans hκ₂) htight.2]
  let W := ∑ x, (G.wt (n := 2) dep s t x : ℝ)
  let U := max (1:ℝ) (W / rowNorm s t)
  have hU : 1 ≤ U := le_max_left _ _
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hvar : K.level.κ' * W ^ 2 ≤ rowNorm s t ^ 2 * (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have he : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := 2) dep s t x : ℝ) *
        v376252 (w536022 dep) 2 K.level.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]; exact hz.gram _ _ _ w062544
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), he]
    exact gram_mass h16 a.depth_count (K.level.w963999.trans hκ₂) htight.1
  have hscaled : 3749 / 10000 * (K.w014017 * U) ^ 2 ≤ (v : ℝ) := by
    unfold U
    rcases max_choice (1:ℝ) (W / rowNorm s t) with eq | eq
    · rw [eq, mul_one]
      exact w573381
    · rw [eq]
      have hr : 0 < rowNorm s t := lt_of_lt_of_le one_pos (one_le_rowNorm s t)
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
      rw [mul_pow, div_pow]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right (hκ₁.trans hκ₂) (sq_nonneg W), hvar]
  have w961853 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) w573381
  have hdens : 1534 / 1000 * (K.w014017 * U) ≤ Real.sqrt (2 * Real.pi * v) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (2 * (31415 / 10000 : ℝ)) * (3749 / 10000 * (K.w014017 * U) ^ 2) ≤ 2 * Real.pi * v :=
      mul_le_mul (by linarith [Real.pi_gt_d4]) hscaled (by positivity) (by positivity)
    nlinarith [sq_nonneg (K.w014017 * U)]
  have hσ : 0 < w225675 w := by
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _)] at w961853
    nlinarith only [w961853, w603083 w]
  have hden : 1534/1000 * (K.w014017 * U) ≤ w225675 w * Real.sqrt (2*Real.pi) := by
    rw [mul_comm _ (v : ℝ), Real.sqrt_mul v.coe_nonneg, w826706,
      Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hσ.le] at hdens
    exact hdens
  let x := K.level.w515110 P E' (G.wt dep s t)
  have hm : w560388.GaussianMid w x ∧ C_gap * dist w x ≤
      757/1000*ε_step*w225675 w := by
    unfold x
    rw [← hunit]
    exact hsmall P hP _ _ w062544
  have hd : dist w x ≤ 2657/100000*ε_step*w225675 w := by
    linarith only [hm.2, mul_le_mul_of_nonneg_right hC (dist_nonneg (x:=w) (y:=x)),mul_pos hε hσ]
  have hr : 0 < rowNorm s t := lt_of_lt_of_le one_pos (one_le_rowNorm s t)
  have hw : max 1 W ≤ rowNorm s t * U := max_le
    (one_le_mul_of_one_le_of_one_le (one_le_rowNorm s t) hU)
    ((div_le_iff₀' hr).mp (show W / rowNorm s t ≤ U from le_max_right _ _))
  have he : 0 ≤ e_small := nonneg_of_mul_nonneg_left (dist_nonneg.trans hdy)
    (lt_of_lt_of_le one_pos (le_max_left _ _))
  have actual : ∀ r : ℝ, 0 < r →
      (e_small * max 1 W / (r * (K.w014017 * U) * ε_step)) ^ 2 ≤
        ((rowNorm s t * (6780/10000) / (3675/1000*r)) ^ 2 / 3) * ε_step := by
    intro r hr'
    let c := rowNorm s t * (6780/10000) / (3675/1000*r)
    have hcmp : e_small * max 1 W / (r * (K.w014017 * U) * ε_step) ≤
        c * (3675/1000 * e_small / (6780/10000*K.w014017*ε_step)) := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw he)
        (by positivity)) ?_
      unfold c
      exact le_of_eq (by field_simp)
    refine (pow_le_pow_left₀ (by positivity) hcmp 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left herr (sq_nonneg c)).trans_eq (by unfold c; ring)
  by_cases box : Charts.BoxRow s t
  · refine (Hinge.direct_budget (r:=38/100) (by norm_num) hm.1 hnorm hσ hε hε₀ hd
      (mul_pos hL hUp) hden hdy (actual _ (by norm_num)) (l : ℝ)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hε.le
    norm_num [rowNorm,Charts.rowCost,box]
  · refine (Hinge.direct_budget (r:=6780/10000) (by norm_num) hm.1 hnorm hσ hε hε₀ hd
      (mul_pos hL hUp) hden hdy (actual _ (by norm_num)) (l : ℝ)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hε.le
    norm_num [rowNorm,Charts.rowCost,box]

end PrimeLiftDec
end LiftCoupling
end ErdosWoods.Three.Decoupled
