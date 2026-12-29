import Three.Decoupled.Half
import Three.Decoupled.Geometric
import Three.Decoupled.Supply
import Three.WeightsLift.Bounds
import Three.Charts.Split
import P.M61457
import P.M15248

/-!
# Decoupled prime lift and small-weight norm/slope estimates

Removes the spurious `K.Q` factors in `w255425` and `w567528` for `n = 2` and
`Fintype.card (w036615 dep) ≤ 16`, replaces `logFactor` and `tight` by explicit
decoupled parameters (`k_sym`), and allows `|M| ≤ exp(M_bound * K.J)` for
`(M_bound : ℝ) ≤ (K.Q : ℝ)^2` so `Bridge.scale ≤ K.Q` is not required.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open w357961.w560388 (w689164)

def normRateDec (Q _k_sym : ℕ) : ℝ :=
  21 * ((Q : ℝ) ^ 5 * Real.sqrt Q)

def normRateFine (Q _k_sym_fine : ℕ) : ℝ :=
  2802 / 1000 * ((Q : ℝ) ^ 5 * Real.sqrt Q)

section Definitions
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]

def PointDec (K : w444176 d 2) {dep : ι → ℕ} (q : Nat.Primes) (Λ : A.X q)
    (F : w536022 dep → w226370) (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F,
    K.w876224 F (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) x (K.w717789 33) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (w225675 x.w219048 + 100 * K.w717789 11) ∧
      ∀ v : A.M.F,
        Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * w530770 v.w219048 x.w219048 -
            100 * K.w717789 11 * K.J * w225675 v.w219048 ≤
          Real.log (q : ℕ) * (A.pl q).b v p

structure PrimeLiftDec (K : w444176 d 2) (dep : ι → ℕ) (τ : ι → ℝ≥0) (k_sym k_sym_fine : ℕ) where
  q : Nat.Primes
  Λ : A.X q
  frame : w536022 dep → w226370
  w683768 : w536022 dep → ℝ
  w734448 : ι → ℕ
  move : (ι → ℤ) → w354531
  mem : q ∈ K.level.w473136
  w907786 : (A.pl q).w907786 Λ = 0
  w024166 : w265253 frame w683768 0
  size : ∀ α, w683768 α ∈ K.level.sizes ∧ K.w544112 ≤ w683768 α
  w938749 : ∀ β, w683768 (β, true) + K.w544112 ≤ w683768 (β, false)
  w592179 : ∀ l, τ l * K.J ≤ w734448 l * Real.log (q : ℕ) ∧
    w734448 l * Real.log (q : ℕ) ≤ 2 * K.J
  w903153 : move 0 = 1
  w299417 : ∀ z, w989505 K q w734448 z →
    w587580 (w982874 (move z) frame) (G.v099498 dep z frame) K.π
  depth_count : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) = 5
  dist_o : Real.log (q : ℕ) * dist Λ v887503.o ≤
    1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J
  top_dec : ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
    v288354.w836350 K.level frame y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -w620020.w680012 d q Λ y ≤
      16 * K.w717789 11 * K.J * w225675 y.w219048 +
        normRateDec K.Q k_sym * K.w014017 * K.J * e +
        K.w717789 40 * K.J
  top_sharp : ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
    v288354.w836350 K.level frame y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -w620020.w680012 d q Λ y ≤
      34 / 100 * K.w717789 11 * K.J * w225675 y.w219048 +
        normRateDec K.Q k_sym * K.w014017 * K.J * e +
        K.w717789 40 * K.J
  top_dec_fine : ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
    v288354.w836350 K.level frame y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -w620020.w680012 d q Λ y ≤
      (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J /
          (2 : ℝ) ^ k_sym_fine +
        33 / 100 * K.w717789 11 * K.J) * w225675 y.w219048 +
        normRateFine K.Q k_sym_fine * K.w014017 * K.J * e +
        K.w717789 40 * K.J
  lower_dec : ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N →
    (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.w876224 frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10) →
    N * (K.w557612 w683768 (G.wt dep s t) - (2 / 10000 + 376 / 1000 * lost s) * K.w717789 11 * K.w014017 * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ
  small : w634958 K q w734448 Λ frame

namespace PrimeLiftDec
variable {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine : ℕ}
  (a : PrimeLiftDec K dep τ k_sym k_sym_fine)

abbrev v732368 (z : ι → ℤ) : Prop := w989505 K a.q a.w734448 z

def HasPoint (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).w907786 p = 0 ∧ PointDec K a.q a.Λ a.frame ω p ∧
    ∀ z, a.v732368 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.w717789 10 * K.J

def w736792 (x : G.v995607 dep (ι → ℤ)) : Prop :=
  a.v732368 x.y ∧ w092124 x.s x.t ∧ Charts.TightWeight x.s x.t

def w653858 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ :=
  w620020.w653858 d a.q (a.move z • a.Λ) T

def w696550 (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) : w539527 A 2 (w536022 dep) :=
  fun P E => (K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b

def w122264 (T : A.M.Sub Unit) (U : w539527 A 2 (w536022 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.v968609 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.w992336 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, w239044 ((P : ℕ) ^ 2) a.frame E (90 * K.π) → w919496.v560712 (A.red P T) (U P E) ≤ ϱ

def w454658 (U : w539527 A 2 (w536022 dep)) : Prop :=
  ∀ P ∈ K.level.w473136, P ≠ a.q → ∀ E, w369767 (fun ω α => E α ω) →
    ∀ h : w354531, (∀ α, w205776 h (E α) = E α) →
      ((A.res P).act.hom h).app Unit (U P E) = U P E

open private w094724 from P.M15248

theorem fix_atom (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) :
    a.w454658 (a.w696550 z s t b) := by
  intro P hP w158248 E hE h hh
  have hF := w564372 a.w734448 z E (w094724 w158248 2) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => w205776 h (w900112 a.q a.w734448 z E α)) =
      w900112 a.q a.w734448 z E := by
    funext ⟨β, b'⟩ ω
    cases b'
    · change w205776 h (E (β, false)) ω + _ * w205776 h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * w205776 h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b) =
    (K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b
  rw [← w058570.w372066, ← w058570.v050755, hz.w163620 _ _ h hF, hfix]

theorem fix_eval {α : Type} (U : α → w539527 A 2 (w536022 dep)) (x : w689164 α)
    (hU : ∀ i, a.w454658 (U i)) :
    a.w454658 fun P E => x.eval fun i => U i P E := by
  intro P hP w158248 E hE h hh
  induction x with
  | atom i => exact hU i P hP w158248 E hE h hh
  | sup x y ihx ihy => exact (v747052.Hom.w107827 _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (v747052.Hom.w102243 _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end PrimeLiftDec
end Definitions

section WeightNorms16
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0}

open private w403157 w322695 w286640 w841967 w310542 w017125 w899580 from P.M60317

theorem wt_sum16 (h16 : Fintype.card (w036615 dep) ≤ 16)
    (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∑ x, (G.wt (n := 2) dep s t x : ℝ) ≤ 32 := by
  calc _ = ∑ α : w536022 dep, ∑ j : Fin 2, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
    _ ≤ ∑ _α : w536022 dep, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro α _
      exact (Finset.sum_le_sum fun j _ => w899580 hst α.1 α.2 j).trans (w322695 zero_le_one _)
    _ ≤ 32 := by
      have c : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
      simp [Fintype.card_prod]
      linarith

private theorem wt_row_le (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (b : Bool) :
    ∑ j : Fin 2, (G.wt dep s t ((β, b), j) : ℝ) ≤ (if b then (t β : ℝ) else (s β : ℝ)) := by
  calc ∑ j : Fin 2, (G.wt dep s t ((β, b), j) : ℝ)
      = ∑ j : Fin 2, (if b then (t β : ℝ) else (s β : ℝ)) *
          (if (j : ℕ) = G.w036615.v879376 β then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [G.wt]
        split_ifs <;> simp
    _ ≤ _ := by
        simpa using w322695 (n := 2) (by split_ifs <;> positivity) (G.w036615.v879376 β)

theorem disj_mass_le (h16 : Fintype.card (w036615 dep) ≤ 16)
    (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hdisj : Charts.DisjWeight s t) :
    ∑ β : w036615 dep, ((t β : ℝ) + (s β : ℝ)) ≤ 16 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
  rcases hdisj with rfl | rfl | ⟨β₀, hs1, ht1⟩
  · calc ∑ β : w036615 dep, ((t β : ℝ) + ((0 : w036615 dep → ℝ≥0) β : ℝ))
        ≤ ∑ _β : w036615 dep, (1 : ℝ) :=
          Finset.sum_le_sum fun β _ => by
            have : (t β : ℝ) ≤ 1 := by exact_mod_cast (hst β).2
            simp; linarith
      _ ≤ 16 := by simp; linarith
  · calc ∑ β : w036615 dep, (((0 : w036615 dep → ℝ≥0) β : ℝ) + (s β : ℝ))
        ≤ ∑ _β : w036615 dep, (1 : ℝ) :=
          Finset.sum_le_sum fun β _ => by
            have : (s β : ℝ) ≤ 1 := by exact_mod_cast (hst β).1
            simp; linarith
      _ ≤ 16 := by simp; linarith
  · classical
    have heq : ∑ β : w036615 dep, ((t β : ℝ) + (s β : ℝ)) =
        ∑ β : w036615 dep, (if β = β₀ then (2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hs1 β, ht1 β]
      split_ifs <;> norm_num
    rw [heq, Finset.sum_ite_eq']
    split_ifs <;> norm_num

theorem wt_sum_tight (h16 : Fintype.card (w036615 dep) ≤ 16)
    (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hdisj : Charts.DisjWeight s t) :
    ∑ x, (G.wt (n := 2) dep s t x : ℝ) ≤ 16 := by
  calc ∑ x, (G.wt (n := 2) dep s t x : ℝ)
      = ∑ β : w036615 dep, ∑ b : Bool, ∑ j : Fin 2, (G.wt dep s t ((β, b), j) : ℝ) :=
        (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)
    _ ≤ ∑ β : w036615 dep, ((t β : ℝ) + (s β : ℝ)) := by
        refine Finset.sum_le_sum fun β _ => ?_
        rw [Fintype.sum_bool]
        exact add_le_add (wt_row_le s t β true) (wt_row_le s t β false)
    _ ≤ 16 := disj_mass_le h16 s t hst hdisj

theorem wt_norm_tight (h : ValidBase K) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (N : ℕ) (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hdisj : Charts.DisjWeight s t) :
    w982958.w530450 K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (347 / 100 * K.w014017) := by
  refine w403157 K.level _ _
    (fun α : w536022 dep => (N : ℝ) * (if α.2 then (t α.1 : ℝ) else (s α.1 : ℝ))) ?_
    (by have := h.w355061; positivity) ?_
  · rintro ⟨β, b⟩
    calc ∑ j : Fin 2, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
        = (N : ℝ) * ∑ j : Fin 2, (G.wt dep s t ((β, b), j) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
              NNReal.coe_mul, NNReal.coe_natCast]
      _ ≤ (N : ℝ) * (if b then (t β : ℝ) else (s β : ℝ)) :=
            mul_le_mul_of_nonneg_left (wt_row_le s t β b) N.cast_nonneg
  · have hsum : ∑ α : w536022 dep,
        ((N : ℝ) * (if α.2 then (t α.1 : ℝ) else (s α.1 : ℝ))) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by
      calc ∑ α : w536022 dep, ((N : ℝ) * (if α.2 then (t α.1 : ℝ) else (s α.1 : ℝ))) ^ 2
          = (N : ℝ) ^ 2 * ∑ β : w036615 dep, ((t β : ℝ) ^ 2 + (s β : ℝ) ^ 2) := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [Fintype.sum_bool]
              simp only [↓reduceIte, Bool.false_eq_true]
              ring
        _ ≤ (N : ℝ) ^ 2 * ∑ β : w036615 dep, ((t β : ℝ) + (s β : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => ?_) (sq_nonneg _)
              have ht1 : (t β : ℝ) ≤ 1 := by exact_mod_cast (hst β).2
              have hs1 : (s β : ℝ) ≤ 1 := by exact_mod_cast (hst β).1
              have ht0 : 0 ≤ (t β : ℝ) := (t β).coe_nonneg
              have hs0 : 0 ≤ (s β : ℝ) := (s β).coe_nonneg
              nlinarith
        _ ≤ (N : ℝ) ^ 2 * 16 :=
              mul_le_mul_of_nonneg_left (disj_mass_le h16 s t hst hdisj) (sq_nonneg _)
        _ = 16 * (N : ℝ) ^ 2 := by ring
    have h2 : 0 ≤ (N : ℝ) ^ 2 * K.w014017 ^ 2 := by positivity
    calc ((2 : ℕ) : ℝ) * K.level.κ * ∑ α : w536022 dep,
          ((N : ℝ) * (if α.2 then (t α.1 : ℝ) else (s α.1 : ℝ))) ^ 2
        ≤ (3751 / 5000 * K.w014017 ^ 2) * (16 * (N : ℝ) ^ 2) :=
          mul_le_mul h.two_kappa_le hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ ((N : ℝ) * (347 / 100 * K.w014017)) ^ 2 := by nlinarith [h2]

private theorem gram_two {σ : Type} [Fintype σ] [DecidableEq σ] (S : w361980 d 2)
    (f : σ × Fin 2 → ℝ) :
    w982958.w028521 S f f = S.κ * ∑ i, ((f (i, 0) + f (i, 1)) ^ 2 + f (i, 1) ^ 2) := by
  unfold w982958.w028521
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have pair (i : Fin 2) :
      ∑ y, f (α, i) * v376252 σ 2 S.κ (α, i) y * f y =
        ∑ j : Fin 2, f (α, i) * ((min (i : ℕ) j + 1) * S.κ) * f (α, j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [v376252]
  simp_rw [pair]
  simp [Fin.sum_univ_two]
  ring

/-- The full delay makes the ramp and extended ramp coincide. -/
theorem diff_norm16 (_h : ValidBase K) (hs : w554842 K dep τ) :
    w982958.w530450 K.level (delayed K dep τ) (extended K dep τ) ≤ 0 := by
  have eq : delayed K dep τ = extended K dep τ := by
    funext x
    rcases x with ⟨x|⟨β, _|_⟩,j⟩
    · rfl
    · have hj := G.w838611 (fun l => (hs.w036579 l).2) β
      interval_cases h' : G.w036615.v879376 β <;> norm_num [delayed, extended, lag, w646265,h']
    · rfl
  rw [eq]
  simp [w982958.w530450,w982958.w028521]

theorem wt_norm16 (h : ValidBase K) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (N : ℕ) (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    w982958.w530450 K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (6 * K.w014017) := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
  have hcard : ∑ _x : w536022 dep, (1 : ℝ) = 2 * Fintype.card (w036615 dep) := by
    simp [Fintype.card_prod]; ring
  refine w403157 K.level _ _ (fun _ : w536022 dep => (N : ℝ)) ?_
    (by have := h.w355061; positivity) ?_
  · rintro ⟨β, b⟩
    calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
          ≤ ∑ j : Fin 2, (N : ℝ) * (if (j : ℕ) = G.w036615.v879376 β then 1 else 0) := by
            gcongr with j
            rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
              NNReal.coe_mul, NNReal.coe_natCast]
            gcongr
            exact w899580 hst β b j
      _ ≤ N := by simpa using w322695 (n := 2) N.cast_nonneg (G.w036615.v879376 β)
  · have hsum : ∑ _x : w536022 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2 := by
      rw [← hcard, Finset.sum_mul, one_mul]
    rw [hsum]
    have hκ : ((2 : ℕ) : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
      h.two_kappa_le.trans (by nlinarith [sq_nonneg K.w014017])
    have h2 : 0 ≤ (N : ℝ) ^ 2 * K.w014017 ^ 2 := by positivity
    calc ((2 : ℕ) : ℝ) * K.level.κ * (2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2)
        ≤ (4 / 5 * K.w014017 ^ 2) * (2 * 16 * (N : ℝ) ^ 2) := by
          refine mul_le_mul hκ ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ ((N : ℝ) * (6 * K.w014017)) ^ 2 := by nlinarith [h2]

theorem diff_norm22 (h : ValidBase K) (hs : w554842 K dep τ) :
    w982958.w530450 K.level (w507064 K dep τ) (w717301 K dep τ) ≤
      7 / 10 * 16 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  refine w403157 K.level _ _
    (Sum.elim (fun _ => 0) fun x : w536022 dep => if x.2 then 0 else ((2 : ℕ) : ℝ)) ?_
    (by have := h.w355061; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [w507064, w717301]
    · calc ∑ j, |(w507064 K dep τ (.inr (β, false), j) : ℝ) -
              w717301 K dep τ (.inr (β, false), j)|
            ≤ ∑ _j : Fin 2, (1 : ℝ) := by
              gcongr with j
              simpa [w507064, w717301] using w841967 (n := 2) (G.w036615.v879376 β) 0 j
        _ = _ := by simp
    · simp [w507064, w717301]
  · have hsum : ∑ α : w028244 K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : w536022 dep => if x.2 then 0 else ((2 : ℕ) : ℝ)) α) ^ 2 =
        Fintype.card (w036615 dep) * ((2 : ℕ) : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have hκ : ((2 : ℕ) : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
      h.two_kappa_le.trans (by nlinarith [sq_nonneg K.w014017])
    calc ((2 : ℕ) : ℝ) * K.level.κ * (Fintype.card (w036615 dep) * ((2 : ℕ) : ℝ) ^ 2)
        ≤ (4 / 5 * K.w014017 ^ 2) * (22 * (2 : ℝ) ^ 2) := by
          refine mul_le_mul hκ ?_ (by positivity) (by positivity)
          push_cast; gcongr
      _ ≤ (7 / 10 * 16 * K.w014017) ^ 2 := by nlinarith [sq_nonneg K.w014017]

private lemma sum_sq_add3 (M : ℕ) :
    ∑ i ∈ Finset.range M, ((i : ℝ) + 3) ^ 2 ≤ (M : ℝ) ^ 3 / 3 + 3 * (M : ℝ) ^ 2 + 9 * (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

private lemma sum_ite_range_eq {M r : ℕ} (hr : r ≤ M) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range M, (if k + 1 ≤ r then f k else 0) = ∑ k ∈ Finset.range r, f k := by
  induction M with
  | zero =>
    have hr0 : r = 0 := by omega
    rw [hr0]
    simp
  | succ M ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact Finset.sum_congr rfl fun k hk => by
        rw [ite_eq_left_iff.2 fun h => absurd (Finset.mem_range.1 hk) (by omega)]
    · rw [Finset.sum_range_succ, ite_eq_right_iff.2 (fun h => by omega), add_zero,
        ih (Nat.le_of_lt_succ hlt)]

/-- Squared norm of a unit spike in the two-step covariance matrix. -/
def spikeCost (β : w036615 dep) : ℝ :=
  if G.w036615.v879376 β = 1 then 2 else 1

theorem short_norm_tau (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (hτ_cub : ∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 78 / 5) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤
      7 / 5 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
  have hgd : w982958.w530450 K.level (w507064 K dep τ) 0 ≤
      7 / 5 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017 := by
    rw [w982958.w530450, gram_two]
    refine Real.sqrt_le_iff.2 ⟨by have := h.w355061; positivity, ?_⟩
    let f := fun x => (w507064 K dep τ x : ℝ) - ((0 : w028244 K dep × Fin 2 → ℝ≥0) x : ℝ)
    let g := fun x : w480783 K dep =>
      if (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1) then ((x.2 : ℕ) : ℝ) + 3 else 0
    have hc1 (β : w036615 dep) : 0 ≤ spikeCost β := by unfold spikeCost; split_ifs <;> norm_num
    have hc2 (β : w036615 dep) : spikeCost β ≤ 2 := by unfold spikeCost; split_ifs <;> norm_num
    have htwo : (∑ α, ((f (α, 0) + f (α, 1)) ^ 2 + f (α, 1) ^ 2)) ≤
        ∑ β : w036615 dep, spikeCost β * ∑ i, g (β,i) ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [f, w507064, Pi.zero_apply, NNReal.coe_zero, sub_zero, add_zero, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hj := G.w838611 (fun l => (hs.w036579 l).2) β
      have hi : 0 ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      by_cases hmem : (i : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 β)
      · have hi' : (i : ℕ) < w183528 K τ (G.w036615.v153197 β) := hmem
        interval_cases h' : G.w036615.v879376 β <;>
          norm_num [spikeCost, w575901, w646265, g, h', hmem, hi'] <;> nlinarith
      · have hi' : ¬ (i : ℕ) < w183528 K τ (G.w036615.v153197 β) := hmem
        simp [w575901, g, hmem, hi']
    refine (mul_le_mul_of_nonneg_left htwo K.level.w963999).trans ?_
    · set U : ℝ := (K.Q : ℝ) ^ 11
      have hU : 1000000 ≤ U :=
        (by norm_num : (1000000 : ℝ) ≤ 100 ^ 3).trans
          ((pow_le_pow_left₀ (by norm_num) h.w768790 3).trans (h.w360916 (by decide : 3 ≤ 11)))
      have hU1 : 1 ≤ U := by linarith
      have hU2 : 1000000 * U ≤ U ^ 2 := by nlinarith
      have hU3' : 1000000 * U ^ 2 ≤ U ^ 3 := by
        rw [pow_succ' U 2]; exact mul_le_mul_of_nonneg_right hU (sq_nonneg U)
      have hsum (β : w036615 dep) :
          ∑ i, g (β,i) ^ 2 =
            ∑ k ∈ Finset.range (w183528 K τ (G.w036615.v153197 β)), ((k : ℝ) + 3) ^ 2 := by
        dsimp only [g]
        have hsq_ite : ∀ i : Fin (K.Q ^ 11 + 1),
            (if (i : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 β) then ((i : ℝ) + 3) else 0) ^ 2 =
            (if (i : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 β) then ((i : ℝ) + 3) ^ 2 else 0) := by
          intro i; split_ifs <;> simp
        simp_rw [hsq_ite]
        rw [Fin.sum_univ_eq_sum_range
          (fun k : ℕ => if k + 1 ≤ w183528 K τ (G.w036615.v153197 β) then ((k : ℝ) + 3) ^ 2 else 0)
          (K.Q ^ 11 + 1)]
        exact sum_ite_range_eq (w614258 hs (G.w036615.v153197 β)).2.1 _
      simp_rw [hsum]
      have hper (β : w036615 dep) :
          ∑ k ∈ Finset.range (w183528 K τ (G.w036615.v153197 β)), ((k : ℝ) + 3) ^ 2 ≤
            (τ (G.w036615.v153197 β) : ℝ) ^ 3 * (U ^ 3 / 3) + 6 / 1000000 * U ^ 3 := by
        set r : ℕ := w183528 K τ (G.w036615.v153197 β)
        set tb : ℝ := (τ (G.w036615.v153197 β) : ℝ) * U
        have hτ0 : 0 ≤ (τ (G.w036615.v153197 β) : ℝ) := (τ _).coe_nonneg
        have hτ1 : (τ (G.w036615.v153197 β) : ℝ) ≤ 1 := by
          exact_mod_cast hs.w814941 (G.w036615.v153197 β)
        have htb0 : 0 ≤ tb := mul_nonneg hτ0 (by positivity)
        have htbU : tb ≤ U := mul_le_of_le_one_left (by positivity) hτ1
        have hr_le : (r : ℝ) ≤ tb + 2 := (w614258 hs (G.w036615.v153197 β)).2.2.2
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        have hmon : (r : ℝ) ^ 3 / 3 + 3 * (r : ℝ) ^ 2 + 9 * (r : ℝ) ≤
            (tb + 2) ^ 3 / 3 + 3 * (tb + 2) ^ 2 + 9 * (tb + 2) := by
          have hr2 : (r : ℝ) ^ 2 ≤ (tb + 2) ^ 2 := pow_le_pow_left₀ hr0 hr_le 2
          have hr3 : (r : ℝ) ^ 3 ≤ (tb + 2) ^ 3 := pow_le_pow_left₀ hr0 hr_le 3
          linarith
        have hexp : (tb + 2) ^ 3 / 3 + 3 * (tb + 2) ^ 2 + 9 * (tb + 2) =
            tb ^ 3 / 3 + 5 * tb ^ 2 + 25 * tb + 98 / 3 := by ring
        have htb2 : tb ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ htb0 htbU 2
        have htb3 : tb ^ 3 / 3 = (τ (G.w036615.v153197 β) : ℝ) ^ 3 * (U ^ 3 / 3) := by
          dsimp only [tb]; ring
        refine (sum_sq_add3 r).trans (hmon.trans ?_)
        rw [hexp, htb3]
        linarith
      have htot : ∑ β : w036615 dep,
          spikeCost β * ∑ k ∈ Finset.range (w183528 K τ (G.w036615.v153197 β)), ((k : ℝ) + 3) ^ 2 ≤
          5201 / 1000 * U ^ 3 := by
        calc ∑ β : w036615 dep,
              spikeCost β * ∑ k ∈ Finset.range (w183528 K τ (G.w036615.v153197 β)), ((k : ℝ) + 3) ^ 2
            ≤ ∑ β : w036615 dep,
                (spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 * (U ^ 3 / 3) +
                12 / 1000000 * U ^ 3) := by
              refine Finset.sum_le_sum fun β _ => ?_
              refine (mul_le_mul_of_nonneg_left (hper β) (hc1 β)).trans ?_
              linarith only [mul_le_mul_of_nonneg_right (hc2 β) (by positivity : (0 : ℝ) ≤ U ^ 3)]
          _ = (∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3) * (U ^ 3 / 3) +
                Fintype.card (w036615 dep) * (12 / 1000000 * U ^ 3) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
          _ ≤ (78 / 5) * (U ^ 3 / 3) + 16 * (12 / 1000000 * U ^ 3) :=
              add_le_add (mul_le_mul_of_nonneg_right hτ_cub (by positivity))
                (mul_le_mul_of_nonneg_right hc (by positivity))
          _ ≤ 5201 / 1000 * U ^ 3 := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ U) 3]
      have hU3 : U ^ 3 = (K.Q : ℝ) ^ 33 := by dsimp only [U]; ring
      have hsq : ((7 / 5 : ℝ) * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017) ^ 2 =
          49 / 25 * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h.w955518.le]
        ring
      rw [hsq]
      have hk : K.level.κ ≤ 3751 / 10000 * K.w014017 ^ 2 := by
        have hk' := h.two_kappa_le
        push_cast at hk'
        linarith
      calc K.level.κ *
            ∑ β : w036615 dep,
              spikeCost β * ∑ k ∈ Finset.range (w183528 K τ (G.w036615.v153197 β)), ((k : ℝ) + 3) ^ 2
          ≤ (3751 / 10000 * K.w014017 ^ 2) * (5201 / 1000 * U ^ 3) :=
            mul_le_mul hk htot
              (Finset.sum_nonneg fun β _ => mul_nonneg (hc1 β) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by positivity)
        _ = (3751 * 5201 / 10000000) * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by rw [hU3]; ring
        _ ≤ 49 / 25 * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by
            nlinarith [mul_nonneg (h.w108856 33).le (sq_nonneg K.w014017)]
  calc K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0
      ≤ K.w861225 * (7 / 5 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017) := by
        gcongr; exact h.w026634.le
    _ = (K.Q : ℝ) ^ 11 * K.w861225 *
          (7 / 5 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017) := by ring
    _ = _ := by rw [h.w486559]; ring

theorem short_norm16 (h : ValidBase K) (h16 : Fintype.card (w036615 dep) ≤ 16) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤
      9 / 4 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
  have hnκ : ((2 : ℕ) : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
    h.two_kappa_le.trans (by nlinarith [sq_nonneg K.w014017])
  have hgd : w982958.w530450 K.level (w507064 K dep τ) 0 ≤
      9 / 4 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017 := by
    refine w403157 K.level _ _
      (Sum.elim (fun x : w480783 K dep => ((x.2 : ℕ) : ℝ) + 3) fun _ => 0) ?_
      (by have := h.w355061; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · calc ∑ j, |(w507064 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin 2, (w646265 (G.w036615.v879376 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [w507064, w575901]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + (2 : ℕ) := w310542 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith
      · simp [w507064]
    · have hsum : ∑ α : w028244 K dep,
          (Sum.elim (fun x : w480783 K dep => ((x.2 : ℕ) : ℝ) + 3)
            (fun _ : w536022 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (w036615 dep) *
            ∑ i ∈ Finset.range (K.Q ^ 11 + 1), ((i : ℝ) + 3) ^ 2 := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_pow two_ne_zero,
          Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 3) ^ 2) (K.Q ^ 11 + 1),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum]
      set U : ℝ := (K.Q : ℝ) ^ 11
      have hU : 1000 ≤ U :=
        (by norm_num : (1000 : ℝ) ≤ 100 ^ 2).trans
          ((pow_le_pow_left₀ (by norm_num) h.w768790 2).trans (h.w360916 (by decide : 2 ≤ 11)))
      have hU2 : 1000 * U ≤ U ^ 2 := by nlinarith
      have hU3' : 1000 * U ^ 2 ≤ U ^ 3 := by
        rw [pow_succ' U 2]; exact mul_le_mul_of_nonneg_right hU (sq_nonneg U)
      have hM : (((K.Q ^ 11 + 1 : ℕ) : ℝ)) = U + 1 := by push_cast; rfl
      have hcub : ∑ i ∈ Finset.range (K.Q ^ 11 + 1), ((i : ℝ) + 3) ^ 2 ≤ 7 / 20 * U ^ 3 := by
        refine (sum_sq_add3 (K.Q ^ 11 + 1)).trans ?_
        rw [hM]
        have hexp : (U + 1) ^ 3 / 3 + 3 * (U + 1) ^ 2 + 9 * (U + 1) =
            U ^ 3 / 3 + 4 * U ^ 2 + 16 * U + 37 / 3 := by ring
        rw [hexp]
        linarith
      have hU3 : U ^ 3 = (K.Q : ℝ) ^ 33 := by dsimp only [U]; ring
      have hsq : ((9 / 4 : ℝ) * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017) ^ 2 =
          81 / 16 * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h.w955518.le]
        ring
      rw [hsq]
      calc ((2 : ℕ) : ℝ) * K.level.κ *
            (Fintype.card (w036615 dep) * ∑ i ∈ Finset.range (K.Q ^ 11 + 1), ((i : ℝ) + 3) ^ 2)
          ≤ (4 / 5 * K.w014017 ^ 2) * (16 * (7 / 20 * U ^ 3)) := by
            refine mul_le_mul hnκ ?_ (by positivity) (by positivity)
            exact mul_le_mul hc hcub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        _ = 112 / 25 * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by rw [hU3]; ring
        _ ≤ 81 / 16 * (K.Q : ℝ) ^ 33 * K.w014017 ^ 2 := by
            nlinarith [mul_nonneg (h.w108856 33).le (sq_nonneg K.w014017)]
  calc K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0
      ≤ K.w861225 * (9 / 4 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) * K.w014017) := by
        gcongr; exact h.w026634.le
    _ = (K.Q : ℝ) ^ 11 * K.w861225 *
          (9 / 4 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017) := by ring
    _ = _ := by rw [h.w486559]; ring

theorem theta_dist22 (h : ValidBase K) (hs : w554842 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    w982958.w530450 K.level (w520435 K dep τ ω) (((K.Q ^ 11 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.w036615.v153197 β)) ≤
      7 / 10 * 24 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  refine w403157 K.level _ _ (fun x : w536022 dep => if x.2 then 2 + ((2 : ℕ) : ℝ) else 0) ?_
    (by have := h.w355061; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [w520435, G.wt]
    · refine w286640 (by norm_num) (G.w036615.v879376 β) _ fun j => ?_
      simp only [w520435, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
      · obtain ⟨-, -, h1, h2⟩ := w614258 hs (G.w036615.v153197 β)
        by_cases hj : (j : ℕ) = G.w036615.v879376 β
        · simp only [hτ, hj, w646265, ↓reduceIte]
          push_cast; rw [abs_le]; constructor <;> linarith
        · simp only [hτ, hj, w646265, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [w017125]
    have hκ : ((2 : ℕ) : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
      h.two_kappa_le.trans (by nlinarith [sq_nonneg K.w014017])
    calc ((2 : ℕ) : ℝ) * K.level.κ * (Fintype.card (w036615 dep) * (2 + ((2 : ℕ) : ℝ)) ^ 2)
        ≤ (4 / 5 * K.w014017 ^ 2) * (22 * (4 : ℝ) ^ 2) := by
          refine mul_le_mul hκ ?_ (by positivity) (by positivity)
          push_cast; gcongr; norm_num
      _ ≤ (7 / 10 * 24 * K.w014017) ^ 2 := by nlinarith [sq_nonneg K.w014017]

end WeightNorms16

section PrimeConstruction
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0}

open private w469701 from P.M17789
open private w310542 w349137 from P.M74046
open private w693725 w496188 from P.M54083
open private w373973 w464897 from P.M78515
open private w536976 w713155 from P.M38777
open private w311924 from P.M42109
open private w582406 w395761 w573407 w144874 from P.M90801
open private w036494 w198957 w065145 w232438 from P.M21430
open private w755242 from P.M79862
open private w622940 w695656 from P.M61457

private theorem cards22_base (h : ValidBase K) (h22 : Fintype.card (w036615 dep) ≤ 22) :
    4 * Fintype.card (w028244 K dep) ≤ 100 * K.Q ^ 11 ∧
    4 * Fintype.card (w480783 K dep) ≤ 100 * K.Q ^ 11 ∧
    4 * Fintype.card (w536022 dep) ≤ 100 * K.Q ^ 11 := by
  have bound := Nat.mul_le_mul_right (K.Q ^ 11 + 3) h22
  have hI : Fintype.card (w028244 K dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, w480783, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    exact le_trans (le_of_eq (by ring)) bound
  have hY : Fintype.card (w480783 K dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI; omega
  have hN : Fintype.card (w536022 dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI; omega
  have h11 := h.w118401.trans (Nat.le_self_pow (by decide : 11 ≠ 0) K.Q)
  omega

private theorem weights22_base (h : ValidBase K) (hs : w554842 K dep τ)
    (h22 : Fintype.card (w036615 dep) ≤ 22) :
    ∑ x, (w575901 K dep τ x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 ∧
    ∑ x, (w717301 K dep τ x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 ∧
    ∀ ω, ∑ x, (w520435 K dep τ ω x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 := by
  have coord {o i : ℕ} (hi : i ≤ K.Q ^ 11 + 1) :
      ∑ j : Fin 2, (w646265 o i j : ℝ) ≤ (K.Q : ℝ) ^ 11 + 3 := by
    have hi' : (i : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hi
    have u := w310542 (n := 2) o i
    push_cast at u; linarith only [u, hi']
  have first (y : w480783 K dep) : ∑ j, (w575901 K dep τ (y, j) : ℝ) ≤ (K.Q : ℝ) ^ 11 + 3 := by
    by_cases hc : (y.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 y.1)
    · simpa only [w575901, hc, ↓reduceIte] using coord (Nat.succ_le_of_lt y.2.2)
    · simp [w575901, hc]; positivity
  have total {c : ℕ} (hc : c ≤ 22 * (K.Q ^ 11 + 3)) :
      (c : ℝ) * ((K.Q : ℝ) ^ 11 + 3) ≤ 106 * (K.Q : ℝ) ^ 22 := by
    have hc' : (c : ℝ) ≤ 22 * ((K.Q : ℝ) ^ 11 + 3) := by exact_mod_cast hc
    have h11 : 10000 ≤ (K.Q : ℝ) ^ 11 :=
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.w768790 2)).trans
        (h.w360916 (by decide))
    calc _ ≤ 22 * ((K.Q : ℝ) ^ 11 + 3) * ((K.Q : ℝ) ^ 11 + 3) := by gcongr
      _ ≤ 106 * (K.Q : ℝ) ^ 22 := by
        have z := mul_le_mul_of_nonneg_left h11 (h.w108856 11).le
        linarith only [z, h11]
  have bound := Nat.mul_le_mul_right (K.Q ^ 11 + 3) h22
  have hI : Fintype.card (w028244 K dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, w480783, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    exact le_trans (le_of_eq (by ring)) bound
  have hY : Fintype.card (w480783 K dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI; omega
  have hN : Fintype.card (w536022 dep) ≤ 22 * (K.Q ^ 11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI; omega
  refine ⟨(w349137 _ _ first).trans (total hY),
    (w349137 _ _ fun x => ?_).trans (total hI),
    fun ω => (w349137 _ _ fun x => ?_).trans (total hN)⟩
  · rcases x with y | ⟨β, _ | _⟩
    · exact first y
    · exact coord (Nat.zero_le _)
    · simp [w717301]; positivity
  · rcases x with ⟨β, _ | _⟩
    · simp [w520435]; positivity
    · by_cases hc : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
      · simpa only [w520435, hc, ↓reduceIte] using
          coord (w614258 hs (G.w036615.v153197 β)).2.1
      · simp [w520435, hc]; positivity

theorem rowsDec {e_small H_supply : ℝ} (hN : ValidBase K)
    (supply : SupplyDec K e_small H_supply) (hs : w554842 K dep τ)
    (h22 : Fintype.card (w036615 dep) ≤ 22) :
    Nonempty (HalfRows K dep τ) := by
  obtain ⟨bound₀, boundp, boundΘ⟩ := weights22_base hN hs h22
  obtain ⟨w496742, I₁, -, w106164⟩ := w792135 (∅ : Finset v642603) (w719274 K dep ∘ Sum.inl)
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w792135 I₁ (w719274 K dep ∘ Sum.inr)
  have w146002 := w637118 w496742 (w719274 K dep ∘ Sum.inl) 0 0 w694143 (fun _ _ => 0)
    (w719274 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1
    (w469701 w106164) (fun _ => le_rfl) (by simp [v780494])
  have w651147 : w265253 (Sum.elim w496742 w694143) (w719274 K dep) 0 := by
    convert w146002 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have w040040 := w386967 _ _ _ w651147 ⟨_, w779453 hs⟩
  obtain ⟨y₀, -, hy₀⟩ := supply.toSupply (Sum.elim w496742 w694143 ∘ Sum.inl)
    (w719274 K dep ∘ Sum.inl) (rampHalf K dep τ)
    (fun x => ⟨(hN.size_mem _).1,
      w636257 _ _ _ (w386967 _ _ _ w651147 ⟨Sum.inl, Sum.inl_injective⟩) x⟩)
    (cards22_base hN h22).2.1 (by
      refine le_trans (Finset.sum_le_sum ?_) bound₀
      rintro ⟨a,j⟩ _
      exact NNReal.coe_le_coe.mpr (delayed_le (K:=K) (dep:=dep) (τ:=τ) (Sum.inl a,j)))
  obtain ⟨yp, w181829, hyp⟩ := supply.toSupply (Sum.elim w496742 w694143) (w719274 K dep)
    (extended K dep τ) (fun x => ⟨(hN.size_mem x).1, w636257 _ _ _ w651147 x⟩)
    (cards22_base hN h22).1 (by
      refine le_trans (Finset.sum_le_sum ?_) boundp
      intro x _
      exact NNReal.coe_le_coe.mpr (extended_le (K:=K) (dep:=dep) (τ:=τ) x))
  choose Θ hΘ using fun ω => supply.toSupply (Sum.elim w496742 w694143 ∘ w766202 K dep τ)
    (w719274 K dep ∘ w766202 K dep τ) (w520435 K dep τ ω)
    (fun x => ⟨(hN.size_mem _).1, w636257 _ _ _ w040040 x⟩)
    (cards22_base hN h22).2.2 (boundΘ ω)
  have hw : ∀ x : w028244 K dep × Fin 2, x.1 ∉ Set.range Sum.inl → delayed K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim w496742 w694143
    y₀ := y₀
    yp := yp
    Θ := Θ
    w821279 := hdisj
    w279447 := fun x => w106164.1 x
    w993046 := fun x => w805796.1 x
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := hN.rep_extend Sum.inl_injective (fun _ _ => rfl) hw hy₀
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2
    w801304 := fun ω => hN.rep_extend (w779453 hs) (w361908 ω).1 (w361908 ω).2 (hΘ ω).2 }⟩

theorem powersDec (hb : ValidBase K) (hp : K.w007501) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → w403962.w226370} {z : σ → ℝ} {α γ : σ} {a : σ × Fin 2 → ℝ≥0}
    {y : A.M.F} (hc : K.w325583 Z z α γ a y 11) :
    K.level.w992336 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.w544112 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → w110946 (A := A) (q := q) Z
        ((A.pl q).v885041 ((m : ℝ≥0) • y))
        (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11)) := by
  obtain ⟨f, hf, B, hB, w424931⟩ := hp Z z α γ a y hc
  refine ⟨B, hB, fun q hqW w713750 m w328243 w513829 => ?_⟩
  have w424931 := (w424931 q hqW w713750 m).trans
    (mul_le_mul_of_nonneg_left (hb.radius_high (show 11 ≤ 59 by decide)) m.cast_nonneg)
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have w504035 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have w740289 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.w544112) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), w504035, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.w544112) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.w108856 60), mul_comm]; exact hb.w987722.2.1
    have h3 := hb.w402796 hb.w987722.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.w987722.1.le (hb.w108856 60).le
    rw [mul_assoc]; linarith
  obtain ⟨g, hg⟩ := w421510 Z (w626543 Z α γ 1 (u : ℤ)) z 0 _ hc.w024166
    (w893123 Z z 0 hc.w024166 α γ hc.ne (u : ℤ))
  have w479898 : w403962.w587580 (w982874 g Z) (w626543 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have w320935 : w403962.w587580 (w982874 g Z) (w626543 Z α γ 1 (u : ℤ)) K.π :=
    le_trans w479898 (div_le_self hb.w987722.1.le (hb.w429866 20))
  have happ : w975189 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      w626543 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ; simp [w975189, w626543, hu]
    · simp [w975189, w626543, hβ]
  refine ⟨g, happ ▸ w479898, ?_⟩
  have w578897 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.rowRadius 11 := hb.radius_one (by decide)
  have w977455 := hb.frame_good (Z' := w626543 Z α γ 1 (u : ℤ)) g hc.w024166 hc.w641148 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hb.w811410 (show 0 < 59 by norm_num))
  have hy := hb.rep_ksmul hc.w456294 hc.rep
  have w445181 : w626543 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [w626543]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [w445181] at h0
  have d0 := hb.rep_metric w977455.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.rowRadius 11 :=
    w496188 w578897 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.w876224 (w626543 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.rowRadius 11) 99 1 :=
    hb.rep_approx w320935 (hb.rep_smul g hc.w024166.1 hy)
  have hU := hf u (by rw [w504035]; exact Real.exp_le_exp.2 w513829)
  have d1 := hb.rep_metric (w977455.2.2 w320935) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.w527087 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.rowRadius 11 :=
    w496188 w578897 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have w247376 : g • (A.pl q).v885041 ((m : ℝ≥0) • y) = (A.pl q).v885041 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.w504797 q g ((m : ℝ≥0) • y) 0 ((A.pl q).v885041 0)).1]
    exact congrArg _ (A.w527087 g _ y)
  have e1 := (w693725 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have w694113 := (w693725 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left w160042 (Nat.cast_nonneg m))
  rw [dist_comm] at w694113 w424931
  rw [w247376]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.rowRadius 11) + m * K.rowRadius 11 + m * (4 * K.rowRadius 11) := by gcongr
    _ ≤ m * (9 * K.rowRadius 11) := by linarith

theorem goodDec (hN : ValidBase K) (hp : K.w007501) (hs : w554842 K dep τ)
    (R : HalfRows K dep τ) (w867326 : List (ι → ℝ≥0)) (M : ℤ) (M_bound : ℕ)
    (w965095 : w867326.length ≤ K.Q) (hM : M ≠ 0)
    (hMb : (M_bound : ℝ) ≤ (K.Q : ℝ) ^ 2)
    (w625586 : |(M : ℝ)| ≤ Real.exp ((M_bound : ℝ) * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), HalfGood R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, R.w489553 q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := w982958.w485728
  have hμ := hN.w837146
  have step_hyp (β : w036615 dep) (i : ℕ)
      (hi : i + 1 ≤ w183528 K τ (G.w036615.v153197 β)) :
      K.w325583 R.Z (w719274 K dep) (w473205 K dep β (i + 1)) (w473205 K dep β i)
        (extended K dep τ) R.yp 11 := by
    have hi1 : i + 1 ≤ K.Q ^ 11 + 1 := hi.trans (w614258 hs _).2.1
    have w802658 : i ≤ K.Q ^ 11 + 1 := i.le_succ.trans hi1
    refine ⟨R.w024166, fun δ => (hN.size_mem δ).2, (hN.card_bounds hs).1, ?_, ?_,
      R.w377796.1, R.w377796.2, ?_, (by
        refine le_trans (Finset.sum_le_sum ?_) (hN.sum_q28 hs).2.1
        intro x _
        exact NNReal.coe_le_coe.mpr (extended_le (K:=K) (dep:=dep) (τ:=τ) x))⟩
    · intro he; have := (w917227 hi1 w802658 he).2; omega
    · rw [w197139 β w802658, w197139 β hi1]
      have h1 := hN.w520487
      have h2 := hN.w169921.2.1
      push_cast; linarith
    · have e1 : (fun j => extended K dep τ (w473205 K dep β (i + 1), j)) =
          lag (G.w036615.v879376 β) (i + 1) := funext (delayed_index hs β hi)
      have e0 : (fun j => extended K dep τ (w473205 K dep β i, j)) =
          lag (G.w036615.v879376 β) i := funext (delayed_index hs β (i.le_succ.trans hi))
      rw [e1, e0]; exact delayed_step hs β i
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
          (powersDec hN hp (step_hyp x.1 x.2 hx)) le_rfl fun P _ hP _ => hP
      · exact w845546 K.level 0 _ _ _
          (w068332 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.w623600 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    hN.rank_low (hN.rank_nsmul (K.Q ^ 24) R.w595336.1)
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num))
  have w094007 := w028742 K.level w867326.toFinset K.level.w068945
    (fun ω P => A.v345744 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => w845546 K.level _ _ _ _
      (transfer K.level _ _ hy₀ (hN.rank_low (R.w000284 ω).1 (hN.w037240 60))) le_rfl
      fun P _ hP => hP.1
  have hMexp : |(M : ℝ)| ≤ Real.exp ((K.Q : ℝ) ^ 2 * K.J) :=
    w625586.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hMb hN.w705503.le))
  have w837422 := w155634 K.level M ((K.Q : ℝ) ^ 2 * K.J) hM (by simpa [Int.cast_abs] using hMexp)
  have w590955 := w159718 K.level _ _ _ _ (w159718 K.level _ _ _ _ w878374 w094007) w837422
  have hU : ((Finset.univ : Finset (w480783 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (hN.card_bounds hs).2.1
  have w075174 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.w360916 (show 1 ≤ 15 by norm_num)
  have hC : (w867326.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le w867326).trans w965095) w075174
  have w686241 : (K.Q : ℝ) ^ 2 * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (hN.w360916 (show 2 ≤ 20 by norm_num))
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
  have w811480 := hN.w520487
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
    rw [w197139 β hi1.le, w197139 β hi1]; push_cast; linarith
  exact w569101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ w328243 (by linarith [hN.w169921.1])

section FromGoodPrime
variable {R : HalfRows K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem compose_steps_dec (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    {Z : w028244 K dep → w226370} {pt : A.X q} {u : ℤ} {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ w183528 K τ (G.w036615.v153197 β) →
      w110946 Z pt (fun v => Function.update v (w473205 K dep β (i + 1))
        (v (w473205 K dep β (i + 1)) + u * v (w473205 K dep β i))) p δ) :
    w110946 Z pt (w078492 K dep τ u) ((K.Q : ℝ) ^ 12 * p)
      (3 / 10 * (512 * (K.Q : ℝ) ^ 11 / 9) * δ) := by
  have hN : ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) ≤ 17 * K.Q ^ 11 :=
    calc ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β)
        ≤ ∑ _β : w036615 dep, (K.Q ^ 11 + 1) := Finset.sum_le_sum fun _ _ => (w614258 hs _).2.1
      _ = Fintype.card (w036615 dep) * (K.Q ^ 11 + 1) := by simp
      _ ≤ 16 * (K.Q ^ 11 + 1) := Nat.mul_le_mul_right _ h16
      _ ≤ 17 * K.Q ^ 11 := by
        have := h.w811410 (i := 0) (j := 11) (by norm_num); rw [pow_zero] at this; omega
  have hN' : ((∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤
      17 * (K.Q : ℝ) ^ 11 := by exact_mod_cast hN
  have hc : 17 * (K.Q : ℝ) ^ 11 ≤ 3 / 10 * (512 * (K.Q : ℝ) ^ 11 / 9) := by
    linarith [h.w108856 11]
  have hp' : 17 * (K.Q : ℝ) ^ 11 ≤ (K.Q : ℝ) ^ 12 := by
    rw [pow_succ' _ 11]
    linarith only [mul_le_mul_of_nonneg_right h.w768790 (h.w108856 11).le, h.w108856 11]
  have w495259 := w464897 hs w512847 w424931 _ _ (fun _ => le_rfl) rfl
  rw [w373973] at w495259
  exact w495259.mono (mul_le_mul_of_nonneg_right (hN'.trans hp') hp)
    (mul_le_mul_of_nonneg_right (hN'.trans hc) hδ)

private theorem ramp_sym_dec (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (_h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5) (hg : HalfGood R q m) :
    w110946 R.Z (R.v922057 q m) (w078492 K dep τ (((q : ℕ) : ℤ) ^ m))
      (K.π / 4) (m * (31 / 100 * K.w014017)) := by
  have hloc : ∀ α, Loc (R.Z α) := R.w024166.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w887369 := (h.frame_good (Z' := R.Z) 1 R.w024166 (fun α => (h.size_mem α).2)
    (h.card_bounds hs).1).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 0) (j := 59) (by norm_num); rw [pow_zero] at this; omega
  have hy := (h.rep_metric w887369 R.w595336 R.w377796.2 (by norm_num) (by norm_num) hc).1
  have hd : dist ((A.pl q).v885041 ((m : ℝ≥0) • R.yp)) (R.v922057 q m) ≤
      m * (0 + (K.rowRadius 11 + K.rowRadius 11 + 1)) := by
    refine (w536976 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, diff_norm16 (τ := τ) h hs]
  have hp : (K.Q : ℝ) ^ 12 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.w889977 K.π (a := 12) (i := 8) (j := 20) rfl]
    have := h.w473987 (i := 0) (j := 8) (by norm_num); rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.w987722.1.le (by norm_num) (by linarith)
  have e1 : (3 / 10 * (512 * (K.Q : ℝ) ^ 11 / 9)) * (m * (9 * K.rowRadius 11)) =
      m * (3 / 10 * K.w717789 0) := by
    rw [← h.w257874 (a := 11) (i := 0) (j := 11) rfl, w444176.rowRadius]; ring
  have w264636 : 51200 * K.rowRadius 11 ≤ K.w014017 := by
    have h0 := h.w057182 (i := 0) (j := 11) (by decide)
    rw [K.w346492] at h0
    unfold w444176.rowRadius
    linarith
  have hL100 := h.radius_one (i := 11) (by decide)
  have hunit : 3 / 10 * K.w717789 0 +
      2 * (0 + (K.rowRadius 11 + K.rowRadius 11 + 1)) ≤
      31 / 100 * K.w014017 := by
    rw [K.w346492]; linarith
  refine ((compose_steps_dec h hs h16 hloc (div_nonneg h.w987722.1.le (h.w108856 20).le)
    (mul_nonneg hm (mul_nonneg (by norm_num) (h.radius_pos 11).le)) hg.step).w340776
    (R.v922057 q m)).mono hp ?_
  rw [e1]; nlinarith [mul_le_mul_of_nonneg_left hunit hm]

private theorem fix_inl_dec (h : ValidBase K) (hs : w554842 K dep τ) (_hg : HalfGood R q m)
    (g : w354531) (hoff : w587580 (w982874 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π) :
    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.rowRadius 11) := by
  have w651147 : w265253 (R.Z ∘ Sum.inl) (w719274 K dep ∘ Sum.inl) 0 :=
    w776761.1 R.Z (w719274 K dep) 0 R.w024166 ⟨Sum.inl, Sum.inl_injective⟩
  have w887369 := (h.frame_good (Z' := R.Z ∘ Sum.inl) 1 w651147 (fun α => (h.size_mem _).2)
    (h.card_bounds hs).2.1).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 0) (j := 59) (by norm_num); rw [pow_zero] at this; omega
  have w495259 := h.rep_approx (i := 99) hoff
    (h.rep_smul g (fun α => R.w024166.1 (Sum.inl α)) R.w370594)
  have hy := h.rep_metric w887369 w495259 R.w370594 (by norm_num) (by norm_num) hc
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.rowRadius 11 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.radius_one (i := 11) (by decide)]
  exact (w713155 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

private theorem dist_o_dec (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (hτ_cub : ∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 78 / 5)
    (hg : HalfGood R q m) :
    Real.log (q : ℕ) * dist (R.v922057 q m) v887503.o ≤
      1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J := by
  have w887369 := (h.frame_good (Z' := R.Z) 1 R.w024166 (fun α => (h.size_mem α).2)
    (h.card_bounds hs).1).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 0) (j := 59) (by norm_num); rw [pow_zero] at this; omega
  have hy := (h.rep_metric w887369 R.w595336 R.w595336 (by norm_num) (by norm_num) hc).2.2.1
  have hlu : m * Real.log (q : ℕ) ≤ K.w861225 := by linarith [hg.hi, h.w169921.1]
  have hsq1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 5 * Real.sqrt K.Q :=
    one_le_mul_of_one_le_of_one_le (h.w429866 5) (Real.one_le_sqrt.2 h.w521076)
  have w153027 : K.rowRadius 22 * K.J ≤
      1 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J := by
    have h1 : K.rowRadius 22 ≤ 1 / 1000 * K.w014017 := by
      have h0 : 100 * K.w717789 22 ≤ K.w014017 := by
        simpa [K.w346492] using h.w057182 (i := 0) (j := 22) (by decide)
      unfold w444176.rowRadius
      linarith [h.w978070 22]
    calc K.rowRadius 22 * K.J ≤ (1 / 1000 * K.w014017) * K.J :=
          mul_le_mul_of_nonneg_right h1 h.w705503.le
      _ ≤ (1 / 1000 * K.w014017 * K.J) * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) :=
          le_mul_of_one_le_right (by have := h.w355061; have := h.w705503; positivity) hsq1
      _ = _ := by ring
  unfold HalfRows.v922057
  rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * w225675 R.y₀.w219048)
      = (m * Real.log (q : ℕ)) * w225675 R.y₀.w219048 := by ring
    _ ≤ K.w861225 * (w982958.w530450 K.level (delayed K dep τ) 0 + K.rowRadius 11) :=
        mul_le_mul hlu (by linarith [(abs_le.1 hy).2]) (w603083 _) h.w026634.le
    _ = K.w861225 * w982958.w530450 K.level (delayed K dep τ) 0 + K.rowRadius 22 * K.J := by
        rw [mul_add, K.rowCost]
    _ ≤ _ := (add_le_add ((mul_le_mul_of_nonneg_left (norm_delayed K dep τ) h.w026634.le).trans (short_norm_tau h hs h16 hτ_cub)) w153027).trans_eq (by ring)

private theorem cond_indep_dec (h : ValidBase K) (hs : w554842 K dep τ)
    (g : w354531)
    (hoff : w587580 (w982874 g R.Z) (w975189 (w078492 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z)
      (K.π / 4)) :
    v288354.w202722 K.level R.I R.v761929 g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : w536022 dep → w226370 :=
      fun β ω => w975189 (w078492 K dep τ u) R.Z (w766202 K dep τ β) ω
  have hπ : 0 < K.π := h.w987722.1
  obtain ⟨B, hB, w264725⟩ := (h.frame_good (g := 1) (Z' := R.Z ∘ Sum.inr)
    (w386967 R.Z (w719274 K dep) 0 R.w024166 Function.Embedding.inr)
    (fun α => (h.size_mem (.inr α)).2) (h.card_bounds hs).2.2).1
  have w122445 : w587580 L (w982874 g R.v761929) (K.π / 4) :=
    w938751 _ _ _ (w472476 _ _ _ hoff fun β v => v (w766202 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP w982678 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have w158248 : P ≠ q := fun e => w982678 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, w636585⟩ := w264725 P hP fun h' => w982678 (Finset.mem_insert_of_mem h')
  obtain ⟨E, hE, hind⟩ := (v288354.w819794 w776761 w464206
      w982958.w485728).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.w993046 α) R.w821279 w636585
  let U := (w311924 w158248 2).unit ^ m
  let f : w036615 dep → (w480783 K dep → ℤ) → ℤ := fun β => (w842430 hs u β).choose
  let Y : w080701.w063112.w934409 R.I → w480783 K dep → ℤ :=
    fun c x => R.Z (.inl x) (v973109 R.I c)
  let w : w536022 dep → (ZMod ((P : ℕ) ^ 2))ˣ := fun α =>
    if α.2 then 1 else U ^ w183528 K τ (G.w036615.v153197 α.1)
  let s : w080701.w063112.w934409 R.I → w536022 dep → ZMod ((P : ℕ) ^ 2) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ 2))
  let e : w080701.w063112.w934409 R.I →
      (w536022 dep → ZMod ((P : ℕ) ^ 2)) ≃ (w536022 dep → ZMod ((P : ℕ) ^ 2)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  let E₁ : w536022 dep → w131897 → ZMod ((P : ℕ) ^ 2) := fun α ω =>
    e (w080701.w886509 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ 2))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ 2)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (w080701.w886509 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => w080701.w063112.w977548 (R.w279447 x) ω
      change s (w080701.w886509 R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ 2)) *
        E (β, false) ω = _
      simp only [s, w, L, U, w975189, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (w842430 hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (w080701.w886509 R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ 2)) *
        E (β, true) ω = _
      simp [s, w, L, hω, w975189, w766202, w078492]
  have w371426 : w239044 ((P : ℕ) ^ 2) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc; push Not at hc
    obtain ⟨α, hα⟩ := hω; exact hα (key ω hc α)
  have w530396 := w806348 _ (w982874 g R.v761929) E₁ _
    (w847934 _ _ _ E₁ K.π (K.π / 4) w371426 w122445)
    (fun β => (R.w024166.1 (w766202 K dep τ β)).w205776 g) g⁻¹
  have w266882 : w982874 g⁻¹ (w982874 g R.v761929) = R.v761929 := by
    funext β; change w205776 (g⁻¹ * g) (R.v761929 β) = R.v761929 β; rw [inv_mul_cancel]; rfl
  rw [w266882] at w530396
  refine ⟨fun α => w205776 g⁻¹ (E₁ α), w645023 _ _ _ _ _ w530396 (by linarith), ?_⟩
  have hfix : (fun ω α => w205776 g⁻¹⁻¹ (w205776 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α; change w205776 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω; rw [inv_mul_cancel]; rfl
  rwa [hfix]

private theorem top_core_of_good (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5)
    (hτ_cub : ∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 78 / 5)
    (hg : HalfGood R q m) {k_sym : ℕ}
    (hk2 : 2 ^ (2 * k_sym) * 2 ≤ K.Q ^ 50)
    (hk3 : 2 * k_sym ≤ 10 * K.Q) :
    ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
      v288354.w836350 K.level R.v761929 y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
      -w620020.w680012 d q (R.v922057 q m) y ≤
        (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J / (2 : ℝ) ^ k_sym +
          33 / 100 * K.w717789 11 * K.J) * w225675 y.w219048 +
          normRateFine K.Q k_sym * K.w014017 * K.J * e +
          K.w717789 40 * K.J := by
  intro y e hy he w305054
  set Λ := R.v922057 q m
  obtain ⟨g, hoff, hdist⟩ := ramp_sym_dec h hs h16 h5 hg
  obtain ⟨-, -, -, -, -, -, -, w365464, -⟩ := v288354.w819794 w776761 w464206 w982958.w485728
  have hsym : v288354.w672840 K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using w365464 K.level R.I R.v761929 g⁻¹ y e _ _ 1 w305054
      (cond_indep_dec h hs g hoff)
  have hgy := h.w410513_smul g hy
  have hnorm : w225675 (g • y).w219048 = w225675 y.w219048 := w444176.w969131 g hy.1
  have hY : 0 ≤ w225675 y.w219048 := w603083 _
  set A0 : ℝ := 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J
  have hvol : (A.pl q).w907786 Λ = 0 := ((A.pl q).w453492 _ 0).2.1
  have hfunc : v288354.w175935 K.level R.I (fun y' => -w620020.w680012 d q Λ y')
      A0 (K.w717789 22 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
    refine ⟨fun y' z hy' hz => ?_, fun g' y' hg' hy' => ?_, fun y' hy' => ?_⟩
    · have := (w620020.w805959.w502595 A d q Λ hvol).2 K.level.w888671 y' z
        K.level.w128037 K.level.w872210.box K.level.w366885 hy'.1 hz.1 hy'.2.1 hz.2.1
      linarith [h.rankEntropy]
    · obtain ⟨I', hdisj, w994600⟩ := hg'
      have w028350 : w587580 (w982874 g' (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
        rw [show w982874 g' (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
          funext fun x => w080701.Renaming.w238273 w994600 hdisj.symm (R.w279447 x)]
        exact (show w587580 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by
          simp [w587580, w080701.v780494]).trans h.w987722.1.le
      have hd := fix_inl_dec h hs hg g' w028350
      have e1 := (w620020.w805959.w096544 A d q g' (g'⁻¹ • Λ)).2.2.1 y' hy'.1
      rw [smul_inv_smul] at e1
      have e2 := (w620020.w805959.lipschitz A d q (g'⁻¹ • Λ) Λ
        ((A.w713460 q g'⁻¹ _).1.trans hvol) hvol).2.1 y'
      have hd' : dist (g'⁻¹ • Λ) Λ = dist (g' • Λ) Λ := by
        rw [← dist_smul g', smul_inv_smul, dist_comm]
      have hn : 0 ≤ w225675 y'.w219048 := dist_nonneg
      have w424931 : Real.log ((q : ℕ) : ℝ) * (w225675 y'.w219048 * dist (g'⁻¹ • Λ) Λ) ≤
          K.w717789 22 * K.J * w225675 y'.w219048 := by
        rw [hd']
        calc Real.log ((q : ℕ) : ℝ) * (w225675 y'.w219048 * dist (g' • Λ) Λ)
            ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y'.w219048 * (m * (3 * K.rowRadius 11))) := by
              gcongr
          _ = (m * Real.log ((q : ℕ) : ℝ)) * (3 * K.rowRadius 11) * w225675 y'.w219048 := by ring
          _ ≤ K.w861225 * (3 * K.rowRadius 11) * w225675 y'.w219048 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (hg.hi.trans (sub_le_self _ h.w169921.1))
              (mul_nonneg (by norm_num) (h.radius_pos 11).le)) hn
          _ = (3 * K.rowRadius 22) * K.J * w225675 y'.w219048 := by
            rw [mul_left_comm K.w861225, K.rowCost]; ring
          _ ≤ K.w717789 22 * K.J * w225675 y'.w219048 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by unfold w444176.rowRadius; linarith only [h.w978070 22]) h.w705503.le) hn
      change -w620020.w680012 d q Λ y' - K.w717789 22 * K.J * w225675 y'.w219048 ≤
        -w620020.w680012 d q Λ (A.tow058570.v481252 g' y')
      rw [e1]; linarith [(abs_le.1 e2).2]
    · calc -w620020.w680012 d q Λ y'
          ≤ Real.log ((q : ℕ) : ℝ) * dist Λ v887503.o * w225675 y'.w219048 :=
            (w620020.w805959.lipschitz A d q _ _ hvol hvol).2.2.2.1 y' hy'.1
        _ ≤ A0 * w225675 y'.w219048 :=
            mul_le_mul_of_nonneg_right (dist_o_dec h hs h16 hτ_cub hg) dist_nonneg
  have w742201 : (2 : ℝ) ^ (2 * k_sym) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk2
  have w792315 : ((2 * k_sym : ℕ) : ℝ) ≤ 10 * K.Q := by exact_mod_cast hk3
  have w977415 : √2 ^ (2 * k_sym) = 2 ^ k_sym := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have w907243 : 2 ^ (2 * k_sym) * (K.Q ^ 10 * K.ρ) ≤ K.level.w128037 :=
    calc 2 ^ (2 * k_sym) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk2)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.w128037 := h.low.1
  have hD := h.w578368
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.w429866 10) hρ
  have hc : 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    h.rankHeight.trans (le_mul_of_one_le_left hD.le hX)
  have w866059 : (2 : ℝ) ^ (2 * k_sym) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2) ≤ K.level.w710886 :=
    calc _ ≤ (2 : ℝ) ^ (2 * k_sym) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k_sym) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.w710886 := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k_sym : ℕ) : ℝ) * K.level.w068945 <
      K.level.w473136.card := by
    apply h.w580372
    have e₁ := h.w473987 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.w473987 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k_sym : ℕ) : ℝ) * K.level.w068945 ≤ 2 * (10 * K.Q) * K.μ := by
      gcongr; exacts [h.w456622.1, h.w456622.2.1]
    rw [pow_one] at e₁
    nlinarith [h.w429866 10, h.w284973, h.w955518]
  have hA0_pos : 0 ≤ A0 := by
    dsimp only [A0]; have := h.w355061; have := h.w705503; positivity
  have ha' : 0 ≤ K.w717789 22 * K.J := mul_nonneg (h.w978070 22).le h.w705503.le
  have main := v288354.geometric w982958.w485728 K.level R.I _ _ _ _ hfunc hA0_pos ha'
    (div_nonneg h.w705503.le (h.w108856 60).le) h.w456622.1 (2 * k_sym) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 w907243 w866059 hsym he hcard
  rw [w977415, hnorm] at main
  have w707154 : (A.pl q).w907786 (g • Λ) = 0 := (A.w713460 q g _).1.trans hvol
  have hinv : w620020.w680012 d q (g • Λ) (g • y) = w620020.w680012 d q Λ y :=
    (w620020.w544116 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((w620020.w927339 A d q _ _ w707154 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have w399197 : Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • Λ) Λ) ≤
      (31 / 100) * K.w717789 11 * K.J * w225675 y.w219048 :=
    calc _ ≤ Real.log (q : ℕ) * (w225675 y.w219048 * (m * (31 / 100 * K.w014017))) := by gcongr
      _ = (m * Real.log (q : ℕ)) * (31 / 100 * K.w014017) * w225675 y.w219048 := by ring
      _ ≤ K.w861225 * (31 / 100 * K.w014017) * w225675 y.w219048 := by
          have := h.w355061; gcongr; linarith [hg.hi, h.w169921.1]
      _ = (31 / 100) * K.w717789 11 * K.J * w225675 y.w219048 := by
          have h₁ := K.w760867 0; rw [zero_add, K.w346492] at h₁
          linear_combination ((31 / 100) * w225675 y.w219048) * h₁
  have w513829 := h.w705503
  have hE : ∀ {i j : ℕ}, i ≤ j → K.w717789 j * K.J ≤ K.w717789 i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.w216088 hij) w513829.le
  have w745764 : ∀ {i j : ℕ}, i < j → 100 * (K.w717789 j * K.J) ≤ K.w717789 i * K.J :=
    fun hij => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.w057182 hij) w513829.le
  have step : ((2 * k_sym : ℕ) : ℝ) * K.w717789 22 ≤ 10 * K.w717789 21 :=
    calc _ ≤ 10 * K.Q * K.w717789 22 :=
            mul_le_mul_of_nonneg_right w792315 (h.w978070 22).le
      _ = _ := by rw [mul_assoc, h.w716782 21]
  have c₁ : (A0 / (2 : ℝ) ^ k_sym + ((2 * k_sym : ℕ) : ℝ) * (K.w717789 22 * K.J) +
      (31 / 100) * K.w717789 11 * K.J) * w225675 y.w219048 ≤
      (A0 / (2 : ℝ) ^ k_sym + 33 / 100 * K.w717789 11 * K.J) * w225675 y.w219048 := by
    have h21 := w745764 (i := 12) (j := 21) (by decide)
    have h12 := w745764 (i := 11) (j := 12) (by decide)
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_right step w513829.le, h21, h12,
        mul_pos (h.w978070 11) w513829]) hY
  have hB : 2 * A0 = normRateFine K.Q k_sym * K.w014017 * K.J := by
    unfold normRateFine A0; ring
  have hrate7 : normRateFine K.Q k_sym ≤ (K.Q : ℝ) ^ 8 := by
    unfold normRateFine
    have hk_le : (k_sym : ℝ) ≤ 5 * K.Q := by push_cast at w792315; linarith
    have hsq_le : Real.sqrt (K.Q : ℝ) ≤ K.Q := by
      rw [Real.sqrt_le_left h.w955518.le]; nlinarith [h.w521076]
    have h105 : (105 : ℝ) * (K.Q : ℝ) ^ 7 ≤ (K.Q : ℝ) ^ 8 := by
      have hq105 : (105 : ℝ) ≤ K.Q := by
        exact_mod_cast (show 105 ≤ K.Q from le_trans (by decide) h.largeQ)
      calc (105 : ℝ) * (K.Q : ℝ) ^ 7 ≤ K.Q * (K.Q : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_right hq105 (h.w108856 7).le
        _ = (K.Q : ℝ) ^ 8 := (pow_succ' _ 7).symm
    calc 2802 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q)
        ≤ 21 * (5 * K.Q) * ((K.Q : ℝ) ^ 5 * K.Q) := by
          have : 2802 / 1000 ≤ 21 * (5 * (K.Q:ℝ)) := by linarith [h.w521076]
          exact mul_le_mul this (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            (by positivity) (by have := h.w955518; positivity)
      _ = 105 * (K.Q : ℝ) ^ 7 := by ring
      _ ≤ (K.Q : ℝ) ^ 8 := h105
  have c₂ : (2 * A0) * K.level.w675907 ≤
      K.w717789 52 * K.J :=
    calc _ ≤ (2 * A0) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (by positivity)
      _ ≤ ((K.Q : ℝ) ^ 8 * K.w014017 * K.J) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hB.le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrate7 h.w355061.le) w513829.le)) (by positivity)
      _ = K.w717789 52 * K.J := by
          have := h.w955518.ne'; rw [K.w057680]; field_simp
  have c₃ : K.w717789 52 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 60 * K.J := by
      rw [K.w057680, div_mul_eq_mul_div]; gcongr
      exact le_mul_of_one_le_left w513829.le h.w416030
    linarith [hE (i := 41) (j := 52) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      w745764 (i := 40) (j := 41) (by norm_num), mul_pos (h.w978070 41) w513829]
  have hadd_Y : (A0 / (2 : ℝ) ^ k_sym + ((2 * k_sym : ℕ) : ℝ) * (K.w717789 22 * K.J)) * w225675 y.w219048 +
      (31 / 100) * K.w717789 11 * K.J * w225675 y.w219048 =
      (A0 / (2 : ℝ) ^ k_sym + ((2 * k_sym : ℕ) : ℝ) * (K.w717789 22 * K.J) +
        (31 / 100) * K.w717789 11 * K.J) * w225675 y.w219048 := by ring
  have hadd_e : (2 * A0) *
      (e + K.level.w675907) =
      (2 * A0) * e +
        (2 * A0) * K.level.w675907 :=
    mul_add _ _ _
  have hBe := mul_le_mul_of_nonneg_right hB.le he
  have hdiscount : 0 ≤ A0 / 2 ^ k_sym * (e + K.level.w675907) := by
    have he' : 0 ≤ K.level.w675907 := Real.sqrt_nonneg _
    positivity
  dsimp only [A0] at c₁ c₂ main hadd_Y hadd_e hBe
  linarith

private theorem top_dec_of_good (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5)
    (hτ_cub : ∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 78 / 5)
    (hg : HalfGood R q m) {k_sym : ℕ}
    (hk1 : 300 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) ≤ (2 : ℝ) ^ k_sym)
    (hk2 : 2 ^ (2 * k_sym) * 2 ≤ K.Q ^ 50)
    (hk3 : 2 * k_sym ≤ 10 * K.Q) :
    ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
      v288354.w836350 K.level R.v761929 y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
      -w620020.w680012 d q (R.v922057 q m) y ≤
        34 / 100 * K.w717789 11 * K.J * w225675 y.w219048 +
          normRateDec K.Q k_sym * K.w014017 * K.J * e +
          K.w717789 40 * K.J := by
  intro y e hy he hrep
  have hcore := top_core_of_good h hs h16 h5 hτ_cub hg hk2 hk3 y e hy he hrep
  have hA0 : 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J / (2 : ℝ) ^ k_sym ≤
      1 / 100 * (K.w717789 11 * K.J) := by
    have hpos3 : 0 < 300 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) := by
      have := h.w955518; positivity
    calc 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J / (2 : ℝ) ^ k_sym
        ≤ 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J /
            (300 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q)) :=
          div_le_div_of_nonneg_left
            (by have := h.w955518; have := h.w355061; have := h.w705503; positivity) hpos3 hk1
      _ = 467 / 100000 * (K.w717789 11 * K.J) := by
          have hsqne : Real.sqrt (K.Q : ℝ) ≠ 0 := (Real.sqrt_pos.2 h.w955518).ne'
          have hqne := h.w955518.ne'
          rw [K.w057680]
          field_simp
          ring
      _ ≤ 1 / 100 * (K.w717789 11 * K.J) := by
          have := mul_pos (h.w978070 11) h.w705503; linarith
  have hnr : normRateFine K.Q k_sym ≤ normRateDec K.Q k_sym := by
    unfold normRateFine normRateDec
    have hk_nn : (0 : ℝ) ≤ k_sym := Nat.cast_nonneg _
    have hq_nn : 0 ≤ (K.Q : ℝ) ^ 5 * Real.sqrt K.Q := by have := h.w955518; positivity
    nlinarith
  have hY : 0 ≤ w225675 y.w219048 := w603083 _
  have hLJe : 0 ≤ K.w014017 * K.J * e := by
    have := h.w355061; have := h.w705503; positivity
  refine hcore.trans ?_
  have h1 := mul_le_mul_of_nonneg_right
    (show 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J / (2 : ℝ) ^ k_sym +
        33 / 100 * K.w717789 11 * K.J ≤ 34 / 100 * K.w717789 11 * K.J by linarith) hY
  have h2 : normRateFine K.Q k_sym * K.w014017 * K.J * e ≤
      normRateDec K.Q k_sym * K.w014017 * K.J * e := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnr hLJe
  linarith

private theorem lower_dec_of_good (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16) (hg : HalfGood R q m) :
    ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N →
      (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.w876224 R.v761929 ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10) →
      N * (K.w557612 (w719274 K dep ∘ w766202 K dep τ) (G.wt dep s t) -
          (2 / 10000 + 376 / 1000 * lost s) * K.w717789 11 * K.w014017 * K.J) ≤
        Real.log (q : ℕ) * (A.pl q).b y (R.v922057 q m) := by
  intro N s t y hN hst hy
  have w463900 := Real.log_natCast_nonneg (q : ℕ)
  set ℓ : ℝ := (m : ℝ) * Real.log (q : ℕ)
  have hℓ0 : 0 ≤ ℓ := mul_nonneg m.cast_nonneg w463900
  have w453151 : ℓ ≤ K.w861225 := hg.hi.trans (by linarith [h.w169921.1])
  have hf := w779453 hs
  let a_ext := Function.extend (Prod.map (w766202 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : w028244 K dep × Fin 2 → ℝ≥0)
  have ha1 : ∀ α j, a_ext (w766202 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j) :=
    fun α j => (hf.prodMap Function.injective_id).extend_apply _ _ (α, j)
  have ha2 : ∀ x, x.1 ∉ Set.range (w766202 K dep τ) → a_ext x = 0 :=
    fun x hx => Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩
  have hnorm_a : w982958.w530450 K.level a_ext 0 ≤ N * (K.Q * K.w014017) := by
    rw [w573407 K.level hf]
    refine (wt_norm16 h h16 N s t hst).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [h.w768790, h.w355061]
  have hterm (p : w536022 dep × Fin 2) :
      (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * w719274 K dep (w766202 K dep τ p.1)) ≤
        ℓ * ((G.wt dep s t p : ℝ) * ∑ y', v376252 (w028244 K dep) 2 K.level.κ
            (Prod.map (w766202 K dep τ) id p) y' * (delayed K dep τ y' : ℝ)) +
          (G.wt dep s t p : ℝ) * (2 * K.w717789 12 * K.w014017 * K.J) +
          ((G.wt dep s t p : ℝ) * (if p.1.2 = false ∧ p.2 = 1 then (1:ℝ) else 0)) *
            (376 / 1000 * K.w717789 11 * K.w014017 * K.J) := by
    obtain ⟨⟨β, b⟩, j⟩ := p
    set S0 := ∑ y', v376252 (w028244 K dep) 2 K.level.κ
      (Prod.map (w766202 K dep τ) id ((β, b), j)) y' * (delayed K dep τ y' : ℝ)
    have w513829 := h.w705503.le
    have w156420 : ∀ x y', 0 ≤ v376252 (w028244 K dep) 2 K.level.κ x y' := fun x y' => by
      have := K.level.w963999; unfold v376252; split_ifs <;> positivity
    have hS : 0 ≤ S0 := Finset.sum_nonneg fun y' _ => mul_nonneg (w156420 _ _) (delayed K dep τ y').2
    by_cases hj : (j : ℕ) = G.w036615.v879376 β
    swap
    · simp [G.wt, hj]
    suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * w719274 K dep (w766202 K dep τ (β, b)) ≤
        ℓ * S0 + 2 * K.w717789 12 * K.w014017 * K.J +
          (if b = false ∧ j = 1 then (1:ℝ) else 0) * (376 / 1000 * K.w717789 11 * K.w014017 * K.J) by
      exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
    have hm2 : ((j : ℕ) : ℝ) + 1 ≤ 2 := by exact_mod_cast j.isLt
    have hκ : K.level.κ ≤ 2 / 5 * K.w014017 ^ 2 := by
      nlinarith [h.w001460.2.1, h.w001460.2.2, sq_nonneg K.w014017]
    have prod_le {z0 : ℝ} (hz0 : 0 ≤ z0) (hz : z0 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
        (((j : ℕ) : ℝ) + 1) * K.level.κ * z0 ≤ 2 * K.w717789 12 * K.w014017 * K.J :=
      calc (((j : ℕ) : ℝ) + 1) * K.level.κ * z0
          ≤ 2 * (2 / 5 * K.w014017 ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
            have := K.level.w963999; gcongr
        _ = 2 * K.w717789 12 * K.w014017 * K.J := by rw [K.w057680]; ring
    obtain ⟨w966046, hP0, w940141, w547309, hW⟩ := h.w169921
    cases b with
    | true =>
      have htrue : w719274 K dep (w766202 K dep τ (β, true)) = K.w544112 := rfl
      have h12_60 := h.w402796 w513829 (i := 12) (j := 60) (by norm_num)
      have h60_nn : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg w513829 (h.w108856 60).le
      simp only [htrue, Bool.true_eq_false, false_and, ite_false, zero_mul, add_zero]
      exact le_add_of_nonneg_of_le (mul_nonneg hℓ0 hS) (prod_le w966046 (by linarith))
    | false =>
      obtain ⟨-, hr, -⟩ := w614258 hs (G.w036615.v153197 β)
      have hr' : (w183528 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hr
      set r : ℝ := (w183528 K τ (G.w036615.v153197 β) : ℝ)
      have hr0 : 0 ≤ r := Nat.cast_nonneg _
      let c : ℝ := if j = 1 then 1 else 0
      have w220495 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S0 + c * K.level.κ := by
        have h₁ : (((j : ℕ) : ℝ) + 1) * K.level.κ * r -
            (if j = 1 then K.level.κ else 0) = S0 := gram_end hs β j hj
        rw [←h₁]
        unfold c
        split <;> linarith
      have hcost : ℓ * (c * K.level.κ) ≤ c * (376 / 1000 * K.w717789 11 * K.w014017 * K.J) := by
        have hc0 : 0 ≤ c := by unfold c; split <;> norm_num
        have hw := h.w001460.2.1.trans h.w001460.2.2
        have b₀ := mul_le_mul w453151 (mul_le_mul_of_nonneg_left hw hc0)
          (mul_nonneg hc0 K.level.w963999) h.w026634.le
        refine b₀.trans ?_
        have hstep : K.w861225 * K.w014017 = K.w717789 11 * K.J := by
          simpa [K.w346492] using K.w760867 0
        linarith only [congrArg (fun x => x * (c * K.w014017)) hstep,
          mul_nonneg hc0 (mul_nonneg h.w026634.le (sq_nonneg K.w014017))]
      simp only [true_and]
      change _ ≤ _ + c * _
      have hz : K.w070873 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
        have w367731 : r ≤ 2 * (K.Q : ℝ) ^ 11 := by linarith [h.w429866 11]
        have w212397 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 49) := by
          rw [← h.w889977 K.J (a := 11) (i := 49) (j := 60) rfl, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right w367731 (div_nonneg w513829 (h.w108856 60).le)
        linarith [h.w402796 w513829 (i := 12) (j := 49) (by norm_num)]
      have w046760 : 0 ≤ K.w070873 := by linarith [div_nonneg w513829 (h.w108856 12).le]
      have hc := prod_le (by positivity) hz
      have w430772 := mul_le_mul hg.lo w220495 (by have := K.level.w963999; positivity) hℓ0
      rw [show w719274 K dep (w766202 K dep τ (β, false)) = K.w070873 + r * K.w861225 from
        w197139 β hr]
      linarith only [w430772,hcost,hc]
  have hgram : (N : ℝ) * (K.w557612 (w719274 K dep ∘ w766202 K dep τ) (G.wt dep s t) -
      (1 / 10000 + 376 / 1000 * lost s) * K.w717789 11 * K.w014017 * K.J) ≤
      ℓ * w982958.w028521 K.level (fun x => (a_ext x : ℝ)) fun x => (delayed K dep τ x : ℝ) := by
    rw [w395761 K.level hf, w144874]
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, lost_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have hsum32 := wt_sum16 h16 s t hst
    have h64 : (∑ p, (G.wt (n := 2) dep s t p : ℝ)) * (2 * K.w717789 12 * K.w014017 * K.J) ≤
        1 / 10000 * K.w717789 11 * K.w014017 * K.J := by
      have h100 : 1000000 * K.w717789 12 ≤ K.w717789 11 := by
        have hq : (1000000 : ℝ) ≤ K.Q := by
          exact_mod_cast le_trans (by decide : 1000000 ≤ 1099511627776) h.largeQ
        exact (mul_le_mul_of_nonneg_right hq (h.w978070 12).le).trans_eq (h.w716782 11)
      calc (∑ p, (G.wt (n := 2) dep s t p : ℝ)) * (2 * K.w717789 12 * K.w014017 * K.J)
          ≤ 32 * (2 * K.w717789 12 * K.w014017 * K.J) :=
            mul_le_mul_of_nonneg_right hsum32
              (by have := h.w978070 12; have := h.w355061; have := h.w705503; positivity)
        _ ≤ (100 * K.w717789 12) * (K.w014017 * K.J) := by
            have := mul_nonneg (h.w978070 12).le (mul_nonneg h.w355061.le h.w705503.le)
            linarith
        _ ≤ 1 / 10000 * K.w717789 11 * K.w014017 * K.J := by
            have := mul_nonneg h.w355061.le h.w705503.le
            nlinarith
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      Function.comp_apply, mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left h64 N.cast_nonneg]
  have hya : K.w876224 R.Z a_ext y (N * K.w717789 33) 10 (K.Q ^ 10) :=
    h.rep_extend hf ha1 ha2 hy
  have w887369 := (h.frame_good (Z' := R.Z) 1 R.w024166 (fun x => (h.size_mem x).2)
    (h.card_bounds hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 10) (j := 59) (by norm_num); have := h.w037240 10; omega
  have hip := (abs_le.1 (h.rep_metric w887369 hya R.w595336 le_rfl (by norm_num) hc).2.1).1
  have w355028 := ((A.pl q).w429547 y ((m : ℝ≥0) • R.y₀)).1
  rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at w355028
  set X₀ := w982958.w530450 K.level (delayed K dep τ) 0
  have hX₀ : K.w861225 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 := by
    refine ((mul_le_mul_of_nonneg_left (norm_delayed K dep τ) h.w026634.le).trans (short_norm16 h h16)).trans ?_
    have hsq_le : Real.sqrt (K.Q : ℝ) ≤ K.Q := by
      rw [Real.sqrt_le_left h.w955518.le]; nlinarith [h.w521076]
    have hq5 : 9 / 4 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) ≤ (K.Q : ℝ) ^ 8 / 2 := by
      have h100 : (9 / 2 : ℝ) * (K.Q : ℝ) ^ 6 ≤ (K.Q : ℝ) ^ 8 := by
        have hq2 : (9 / 2 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
          le_trans (by linarith [h.w768790]) (le_self_pow₀ h.w521076 two_ne_zero)
        calc (9 / 2 : ℝ) * (K.Q : ℝ) ^ 6 ≤ (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 6 :=
              mul_le_mul_of_nonneg_right hq2 (h.w108856 6).le
          _ = (K.Q : ℝ) ^ 8 := by ring
      calc 9 / 4 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q)
          ≤ 9 / 4 * ((K.Q : ℝ) ^ 5 * K.Q) := by gcongr
        _ = (9 / 2 * (K.Q : ℝ) ^ 6) / 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 8 / 2 := by gcongr
    calc 9 / 4 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J
        ≤ ((K.Q : ℝ) ^ 8 / 2) * K.w014017 * K.J := by
          have := h.w355061; have := h.w705503; gcongr
      _ = (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 := by ring
  have herr_rem :
      ℓ * (N * K.w717789 33 * X₀ +
        K.rowRadius 11 * (w982958.w530450 K.level a_ext 0 + 2 * (N * K.w717789 33)) + 1) ≤
      (N : ℝ) * (1 / 10000 * K.w717789 11 * K.w014017 * K.J) := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    set P := (N : ℝ) * (K.w014017 * K.J)
    have hP0 : 0 ≤ P := by have := h.w355061; have := h.w705503; positivity
    have w406841 : (K.Q : ℝ) ^ 8 * K.w717789 33 = K.w717789 25 := h.w257874 rfl
    have w776187 : (K.Q : ℝ) ^ 4 * K.rowRadius 22 ≤ K.w717789 18 :=
      (mul_le_mul_of_nonneg_left (h.radius_le 22) (h.w108856 4).le).trans_eq (h.w257874 rfl)
    have eL : K.w861225 * K.rowRadius 11 = K.rowRadius 22 * K.J := K.rowCost 11
    have b₁ : ℓ * (N * K.w717789 33 * X₀) ≤ K.w717789 25 * P / 2 := by
      have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 :=
        (mul_le_mul_of_nonneg_right w453151 (Real.sqrt_nonneg _)).trans hX₀
      calc ℓ * (N * K.w717789 33 * X₀) = N * K.w717789 33 * (ℓ * X₀) := by ring
        _ ≤ N * K.w717789 33 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg N.cast_nonneg (h.w978070 33).le)
        _ = K.w717789 25 * P / 2 := by dsimp only [P]; rw [← w406841]; ring
    have b₂ : ℓ * (K.rowRadius 11 *
        (w982958.w530450 K.level a_ext 0 + 2 * (N * K.w717789 33))) ≤ K.w717789 18 * P := by
      have w356648 : K.w717789 33 ≤ K.w014017 := K.w346492 ▸ h.w216088 (by norm_num)
      have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 4 := by
        have := h.w473987 (i := 1) (j := 4) (by norm_num); linarith [h.w521076, pow_one (K.Q : ℝ)]
      calc ℓ * (K.rowRadius 11 * (w982958.w530450 K.level a_ext 0 + 2 * (N * K.w717789 33)))
          ≤ K.w861225 * (K.rowRadius 11 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
            mul_le_mul w453151 (mul_le_mul_of_nonneg_left
              (by nlinarith [N.cast_nonneg (α := ℝ)]) (h.radius_pos 11).le)
              (mul_nonneg (h.radius_pos 11).le (add_nonneg (Real.sqrt_nonneg _)
                (mul_nonneg zero_le_two (mul_nonneg N.cast_nonneg (h.w978070 33).le))))
              h.w026634.le
        _ = K.rowRadius 22 * ((K.Q : ℝ) + 2) * P := by
            dsimp only [P]; linear_combination (K.Q + 2) * (N * K.w014017) * eL
        _ ≤ K.rowRadius 22 * (K.Q : ℝ) ^ 4 * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.radius_pos 22).le) hP0
        _ ≤ K.w717789 18 * P := by
            rw [mul_comm (K.rowRadius 22)]; exact mul_le_mul_of_nonneg_right w776187 hP0
    have b₃ : ℓ ≤ K.w717789 18 * P := by
      have w065034 : K.w861225 ≤ K.J := div_le_self h.w705503.le (h.w429866 11)
      have h1 : 1 ≤ K.w717789 18 * N * K.w014017 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (h.w823120 (by norm_num)) hN1) h.w416030
      calc ℓ ≤ K.J := w453151.trans w065034
        _ ≤ K.w717789 18 * N * K.w014017 * K.J := le_mul_of_one_le_left h.w705503.le h1
        _ = K.w717789 18 * P := by dsimp only [P]; ring
    have hm18 : 3 * K.w717789 18 ≤ 1 / 10000 * K.w717789 11 := by
      have c2 := h.w057182 (i := 11) (j := 12) (by norm_num)
      have c3 := h.w057182 (i := 12) (j := 13) (by norm_num)
      have c4 := h.w057182 (i := 13) (j := 18) (by norm_num)
      linarith [h.w978070 18]
    have hb := mul_le_mul_of_nonneg_right (h.w216088 (by decide : 18 ≤ 25)) hP0
    have hmP := mul_le_mul_of_nonneg_right hm18 hP0
    have h18P := mul_nonneg (h.w978070 18).le hP0
    dsimp only [P] at b₁ b₂ b₃ hb hmP h18P
    linarith
  have := mul_le_mul_of_nonneg_left w355028 w463900
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ0
  unfold HalfRows.v922057
  linarith

private theorem small_dec_of_good (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5) (hg : HalfGood R q m) :
    w634958 K q (fun l => m * w183528 K τ l) (R.v922057 q m) R.v761929 := by
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
    w607907, w851231, -, -, -, -, -⟩ := w776761
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨w778375, w656620, w546845'⟩ := ramp_sym_dec h hs h16 h5 hg
  have w546845 : dist (w778375 • R.v922057 q m) (R.v922057 q m) ≤ m * (2 * 16 * K.w014017) :=
    w546845'.trans (mul_le_mul_of_nonneg_left (by linarith [h.w355061]) m.cast_nonneg)
  have w512847 : ∀ α, Loc (R.Z α) := R.w024166.1
  have hπ := h.w987722.1
  have w143018 : w180949 (fun β : w036615 dep => (.inr (β, false) : w028244 K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h' => by simpa using h', fun β β' h' => by simp at h'⟩
  have w277716 : ∀ β : w036615 dep, |((y (G.w036615.v153197 β) : ℤ) : ℝ)| *
      Real.exp (w719274 K dep (.inr (β, true)) + K.w544112) ≤
        Real.exp (w719274 K dep (.inr (β, false))) := fun β =>
    calc |((y (G.w036615.v153197 β) : ℤ) : ℝ)| * Real.exp (K.w544112 + K.w544112)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.w544112 + K.w544112) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.w544112) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.w070873 := Real.exp_le_exp.2 h.w169921.2.2.2.1
  obtain ⟨w327204, w832956⟩ := h.shift_frame (fun β => y (G.w036615.v153197 β)) w143018
    hs.w345748 R.w024166 w277716
  change w587580 _ (w975189 (w716716 K dep y) R.Z) _ at w832956
  have w026338 : w587580 (w982874 w327204 (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := w419093 _ _ _ w832956 fun (x : w480783 K dep) v => v (.inl x)
    simp only [w975189, w434965] at this; exact this
  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.rowRadius 11) :=
    fix_inl_dec h hs hg w327204 (w026338.trans (by linarith))
  refine ⟨w778375⁻¹ * w327204 * w778375, ?_, ?_⟩
  · set Λ := R.v922057 q m
    have hdist : dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ ≤
        2 * dist (w778375 • Λ) Λ + dist (w327204 • Λ) Λ :=
      calc dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ
          = dist (w327204 • w778375 • Λ) (w778375 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul w778375, smul_inv_smul]
        _ ≤ dist (w327204 • w778375 • Λ) (w327204 • Λ) + dist (w327204 • Λ) Λ +
              dist Λ (w778375 • Λ) := dist_triangle4 _ _ _ _
        _ = 2 * dist (w778375 • Λ) Λ + dist (w327204 • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have w418460 : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 :=
      hg.hi.trans (by linarith [h.w169921.1])
    have w341140 : K.w861225 * (16 * K.w014017) = 16 * K.w717789 11 * K.J := by
      have h1 := K.w760867 0; rw [zero_add, K.w346492] at h1; linear_combination 16 * h1
    have w776187 := K.rowCost 11
    have w153027 : K.rowRadius 22 ≤ K.w717789 11 :=
      (h.radius_le 22).trans (h.w216088 (by decide))
    have w206190 : 100 * K.w717789 11 ≤ K.w717789 10 := h.w057182 (by norm_num)
    have hB : 0 ≤ 4 * (16 * K.w014017) + 3 * K.rowRadius 11 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h.w355061.le))
        (mul_nonneg (by norm_num) (h.radius_pos 11).le)
    calc Real.log (q : ℕ) * dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * 16 * K.w014017)) + m * (3 * K.rowRadius 11)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * (16 * K.w014017) + 3 * K.rowRadius 11) := by ring
      _ ≤ K.w861225 * (4 * (16 * K.w014017) + 3 * K.rowRadius 11) :=
          mul_le_mul_of_nonneg_right w418460 hB
      _ = (64 * K.w717789 11 + 3 * K.rowRadius 22) * K.J := by
          linear_combination 4 * w341140 + 3 * w776187
      _ ≤ K.w717789 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.w978070 11]) h.w705503.le
  · set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have w926895 : w587580 (w982874 w778375 R.v761929)
        (fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α)) (K.π / 4) :=
      w419093 _ _ _ w656620 fun α v => v (w766202 K dep τ α)
    have w023921 : ∀ α, Loc (w982874 w778375 R.v761929 α) := fun α => (w512847 _).w205776 w778375
    have w983509 : ∀ α, Loc ((fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω)
        (w766202 K dep τ α) : w536022 dep → w226370) α) :=
      fun α => w036494 R.Z w512847 fun v => w078492 K dep τ u v (w766202 K dep τ α)
    have E2 := w970287 _ _ _ w327204 w023921 w983509 w926895
    have w608183 : w587580 (w982874 w327204
        fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α))
        (fun α ω => w078492 K dep τ u (w716716 K dep y fun α' => R.Z α' ω) (w766202 K dep τ α))
        (K.π / 4) :=
      w419093 _ _ _ w832956 fun α v => w078492 K dep τ u v (w766202 K dep τ α)
    have w248003 : (fun α (ω : w131897) => w078492 K dep τ u (w716716 K dep y fun α' => R.Z α' ω)
          (w766202 K dep τ α)) =
        G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l))
          (fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α)) := by
      funext α ω; rw [w198957]; simp only [pow_mul, ← hu]
      exact congrFun (w151610 hs u y fun α' => R.Z α' ω) α
    rw [w248003] at w608183
    have E6 := w419093 _ _ _ (w607907 _ _ _ w926895) fun α v =>
      G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l)) v α
    rw [← w065145, ← w065145] at E6
    have T := w851231 _ _ _ _ _ (w851231 _ _ _ _ _ E2 w608183) E6
    have w262874 : ∀ α, Loc (w982874 w327204 (w982874 w778375 R.v761929) α) :=
      fun α => ((w512847 _).w205776 w778375).w205776 w327204
    have w805789 : ∀ α, Loc (G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l))
        (w982874 w778375 R.v761929) α) := by
      intro α; rw [w065145]
      exact w036494 (w982874 w778375 R.v761929) w023921 fun v =>
        G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l)) v α
    have E7 := w970287 _ _ _ w778375⁻¹ w262874 w805789 T
    have hInv : w982874 w778375⁻¹ (w982874 w778375 R.v761929) = R.v761929 := by
      rw [← hComp, inv_mul_cancel]; rfl
    have hH : w982874 (w778375⁻¹ * w327204 * w778375) R.v761929 =
        w982874 w778375⁻¹ (w982874 w327204 (w982874 w778375 R.v761929)) := by
      rw [hComp, hComp]
    rw [w232438, hInv, ← hH] at E7
    exact E7.trans (by linarith)

private theorem move_dec_of_good (h : ValidBase K) (hs : w554842 K dep τ) (hg : HalfGood R q m) :
    (∀ l, τ l * K.J ≤ (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * w183528 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → w354531, mv 0 = 1 ∧
        ∀ z, w989505 K q (fun l => m * w183528 K τ l) z →
          w587580 (w982874 (mv z) R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π ∧
            w587580 (w982874 (mv z) R.v761929) (G.v099498 dep z R.v761929) K.π := by
  refine ⟨fun l => ?_, ?_⟩
  · obtain ⟨-, hr, hlo, _⟩ := w614258 hs l
    have w551961 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
    have hr' : (w183528 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hr
    have hQ := h.w473987 (i := 0) (j := 11) (by norm_num)
    have w513829 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J := h.w486559
    have hb : (K.Q : ℝ) ^ 11 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 49 :=
      h.w889977 K.J (by norm_num)
    have hb' : 100 * (K.J / (K.Q : ℝ) ^ 49) ≤ K.w861225 :=
      h.w402796 h.w705503.le (by norm_num)
    have hX := h.w169921.1
    have hL := h.w026634
    rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
    have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
    exact ⟨by nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity),
        mul_le_mul_of_nonneg_left (h.w108856 11).le w551961],
      by nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.w861225)) hx0 (by positivity)]⟩
  have hsep : w180949 (fun β : w036615 dep => w766202 K dep τ (β, false))
      fun β => (.inr (β, true) : w028244 K dep) :=
    ⟨fun _ _ e => (Prod.mk.inj (w779453 hs e)).1,
      fun _ _ e => Bool.false_ne_true (Prod.mk.inj (w779453 hs e)).2⟩
  have hbound_z {z : ι → ℤ} (hz : w989505 K q (fun l => m * w183528 K τ l) z)
      (β : w036615 dep) :
      |(z (G.w036615.v153197 β) : ℝ)| * Real.exp (w719274 K dep (.inr (β, true)) + K.w544112) ≤
        Real.exp (w719274 K dep (w766202 K dep τ (β, false))) := by
    set r := w183528 K τ (G.w036615.v153197 β)
    have hW : w719274 K dep (w766202 K dep τ (β, false)) = K.w070873 + r * K.w861225 :=
      w197139 β (w614258 hs _).2.1
    have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
    have w462571 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.w861225) := by
      rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.w169921.1))
        (by positivity : (0 : ℝ) ≤ r)
      linarith
    rw [hW, show w719274 K dep (.inr (β, true)) = K.w544112 from rfl]
    calc |(z (G.w036615.v153197 β) : ℝ)| * Real.exp (K.w544112 + K.w544112)
        ≤ Real.exp (r * K.w861225) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
            Real.exp (K.w544112 + K.w544112) := by gcongr; exact (hz _).trans (by gcongr)
      _ ≤ Real.exp (K.w070873 + r * K.w861225) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith [h.w169921.2.2.2.1]
  have hex : ∀ z, ∃ g : w354531, w989505 K q (fun l => m * w183528 K τ l) z →
      w587580 (w982874 g R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : w989505 K q (fun l => m * w183528 K τ l) z
    · obtain ⟨g, hg'⟩ := h.shift_frame (fun β => z (G.w036615.v153197 β)) hsep hs.w345748
        R.w024166 (hbound_z hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.w987722.1])⟩
    · exact ⟨1, fun h' => absurd h' hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : w587580 (w982874 (if z = 0 then 1 else (hex z).choose) R.Z)
      (w975189 (w521337 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : w975189 (w521337 K dep τ 0) R.Z = R.Z := by
        funext x ω; simp [w975189, w521337, w582202]
      rw [e, show w982874 1 R.Z = R.Z from rfl]
      simp [w587580, w080701.v780494, h.w987722.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.v099498 dep z R.v761929 =
      fun α ω => w975189 (w521337 K dep τ z) R.Z (w766202 K dep τ α) ω := by
    funext α ω
    have e := congrFun (w093456 hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.v099498, HalfRows.v761929, w975189] using e.symm
  rw [e]
  exact w472476 _ _ _ key fun α v => v (w766202 K dep τ α)

private theorem point_dec_of_good (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16) (hg : HalfGood R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.w489553 q ω) :
    PointDec K q (R.v922057 q m) R.v761929 ω (R.w368079 q m ω) := by
  intro x hx
  have w002935 := (h.frame_good (Z' := R.v761929) 1 R.w495615 (fun α => (h.size_mem _).2)
    (h.card_bounds hs).2.2).2.1
  have w700684 : ∀ β : w036615 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.w036615.v153197 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.w036615.v153197 β) with e | e <;> simp [e, hs.w814941]⟩
  have w145892 : 1 + (K.Q ^ 11 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 21 < 59 by norm_num)
    have := h.w037240 10
    have : K.Q ^ 10 ≤ K.Q ^ 21 := Nat.pow_le_pow_right (by linarith [h.w118401]) (by norm_num)
    have : (K.Q ^ 11 + 1) * K.Q ^ 10 = K.Q ^ 21 + K.Q ^ 10 := by ring
    linarith
  have w564439 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 10 < 59 by norm_num); omega
  have w420811 := (h.rep_metric w002935 (R.w000284 ω) (h.rep_nsmul (K.Q ^ 11) hx)
    (by norm_num) le_rfl w145892).1
  have hxx := (h.rep_metric w002935 hx hx le_rfl le_rfl w564439).2.2.1
  have w469651 := theta_dist22 h hs ω hω
  have hwt := wt_norm16 h h16 1 0 _ w700684
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have w513829 := h.w705503
  have hL := h.w026634
  have w485201 (i : ℕ) : K.w717789 i ≤ K.w014017 :=
    (h.w216088 (Nat.zero_le i)).trans_eq K.w346492
  have w088604 : ((K.Q ^ 11 : ℕ) : ℝ) * K.w717789 33 = K.w717789 22 := by
    rw [Nat.cast_pow]; exact h.w257874 rfl
  have w341140 : K.w861225 * (24 * K.w014017) = 24 * K.w717789 11 * K.J := by
    simp only [w444176.w861225, w444176.w057680]; field_simp
  have w931234 : 100 * K.w717789 11 ≤ 100 * K.w717789 11 := le_rfl
  have w006042 := h.w978070 11
  have ha : w225675 x.w219048 ≤ K.Q * K.w014017 := by
    have h7 : w225675 x.w219048 ≤ 7 * K.w014017 := by
      linarith [(abs_le.1 hxx).2, w485201 33]
    exact h7.trans (mul_le_mul_of_nonneg_right (by linarith [h.w768790]) h.w355061.le)
  have hδ : dist (R.Θ ω).w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) ≤ 24 * K.w014017 := by
    rw [← w560912.w500733]
    refine (w560912.w473092 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 w420811).2, h.radius_le 11, w485201 11, w485201 22, h.w416030]
  have ht : w225675 (R.Θ ω).w219048 ≤ (K.Q : ℝ) ^ 11 * w225675 x.w219048 + 24 * K.w014017 := by
    have h₁ : w225675 (R.Θ ω).w219048 ≤
        dist (R.Θ ω).w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) +
        w225675 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) := dist_triangle _ _ _
    rw [w903466.w889675, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ; linarith
  have w463900 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have w625572 : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 :=
    hg.hi.trans (sub_le_self _ h.w169921.1)
  have w065034 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J := h.w486559
  have w180220 : 24 * K.w717789 11 * K.J ≤ 100 * K.w717789 11 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) w513829.le
  constructor
  · have hd : dist (R.w368079 q m ω) (R.v922057 q m) ≤ m * w225675 (R.Θ ω).w219048 := by
      unfold HalfRows.w368079 HalfRows.v922057
      rw [w903466.w658576]
      refine ((A.pl q).w453492 _ _).1.trans_eq ?_
      rw [← v767908.w333656, dist_comm, w903466.w809199, w560912.w500733, w903466.w889675,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.w368079 q m ω) (R.v922057 q m)
        ≤ m * Real.log (q : ℕ) * w225675 (R.Θ ω).w219048 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd w463900.le
      _ ≤ K.w861225 * ((K.Q : ℝ) ^ 11 * w225675 x.w219048 + 24 * K.w014017) :=
          mul_le_mul w625572 ht (w603083 _) hL.le
      _ = K.J * w225675 x.w219048 + 24 * K.w717789 11 * K.J := by
          rw [mul_add, w341140, ← w065034]; ring
      _ ≤ K.J * (w225675 x.w219048 + 100 * K.w717789 11) := by linarith
  · intro v
    have w573381 := w603083 v.w219048
    unfold HalfRows.w368079 HalfRows.v922057
    rw [w903466.w658576]
    have g1 := w620020.w805959.w617739 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at g1
    have g2 := w620020.w805959.w299765 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
      R.w370594.1.1 (R.w000284 ω).1.1 R.w370594.1.2.1 (R.w000284 ω).1.2.1 (h.w037240 24)
    push_cast at g2
    have hcol : A.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_); rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * w620020.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m ^ 2 * (w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * w225675 (R.Θ ω).w219048 ^ 2 / (2 * (K.Q : ℝ) ^ 24)))
        (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * w225675 (R.Θ ω).w219048 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 +
            m ^ 2 * (w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) ^ 2 := by field_simp
      linarith
    have w423507 := w603083 (R.Θ ω).w219048
    have hsq := w755242 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤
        3 * (24 * K.w014017) := by
      have w687945 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.w108856 30)).2 (h.w429866 30)
      have h12 : w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤ 2 * (24 * K.w014017) := by
        rw [div_le_iff₀ (h.w108856 12)]
        have hxa := mul_le_mul_of_nonneg_left ha (h.w108856 11).le
        have h11_12 : (K.Q : ℝ) ^ 11 * (K.Q * K.w014017) = (K.Q : ℝ) ^ 12 * K.w014017 := by ring
        have h1_12 := mul_le_mul_of_nonneg_right (h.w429866 12) h.w355061.le
        linarith
      linarith [h.w416030]
    have w168253 :
        Real.log (q : ℕ) * (w225675 v.w219048 *
          √(2 * w620020.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀))) ≤
          3 * (w225675 v.w219048 * (24 * K.w717789 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg w463900.le w573381)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul w625572 hb (by positivity) hL.le) w573381
      rw [← w341140]; linarith
    have hip := w903466.w000746 v.w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) (R.Θ ω).w219048
    rw [w903466.w659468, NNReal.coe_natCast, dist_comm] at hip
    have w245284 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul w625572 (mul_le_mul_of_nonneg_left hδ w573381)
      (mul_nonneg w573381 dist_nonneg) hL.le).trans_eq
      (show _ = w225675 v.w219048 * (24 * K.w717789 11 * K.J) by rw [← w341140]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 11 - K.J| ≤ K.J / (K.Q : ℝ) ^ 49 := by
      have e : (K.Q : ℝ) ^ 11 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 49 :=
        h.w889977 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.w108856 11).le
      have h₂ := mul_le_mul_of_nonneg_left w625572 (h.w108856 11).le
      rw [mul_sub] at h₁; rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 49 * (K.Q * K.w014017) ≤ K.w717789 11 * K.J := by
      calc _ = K.w717789 48 * K.J := by rw [w444176.w057680]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.w216088 (by norm_num)) w513829.le
    have w786343 : -(w225675 v.w219048 * (K.w717789 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 11 - K.J) * w530770 v.w219048 x.w219048 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 49 * (w225675 v.w219048 * (K.Q * K.w014017)) :=
            mul_le_mul hN ((w903466.w248048 _ _).trans (mul_le_mul_of_nonneg_left ha w573381))
              (abs_nonneg _) (by positivity)
        _ = w225675 v.w219048 * (K.J / (K.Q : ℝ) ^ 49 * (K.Q * K.w014017)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε w573381
    have w500233 := mul_le_mul_of_nonneg_left w931234 (mul_nonneg w573381 w513829.le)
    have w457809 := mul_le_mul_of_nonneg_left g1 w463900.le
    have w583857 := mul_nonneg w573381 (mul_pos w006042 w513829).le
    push_cast at w245284 hdist
    linarith

private theorem point_move_dec (h : ValidBase K) (hs : w554842 K dep τ)
    (hg : HalfGood R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : w354531)
    (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : w587580 (w982874 g R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤
      K.w717789 10 * K.J := by
  have w474264 := h.radius_one (i := 11) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.w811410 (i := 0) (j := j + 1) j.succ_pos
  have hw := h.rep_box R.w595336 (R.w801304 ω) (le_trans (by norm_num) (hQ 59))
  have w731111 := h.rep_approx (i := 99) hoff (h.rep_smul g R.w024166.1 hw)
  have w735764 := (w444176.w469295 _ _ _ _ _ _ _ (w622940 hs) fun β => ?_).1 w731111
  · have w887369 := (h.frame_good (Z' := R.Z) g R.w024166 (fun x => (h.size_mem x).2)
      (h.card_bounds hs).1).2.1
    have hd := h.rep_metric w887369 w735764 hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.rowRadius 11 := by
      have := (abs_le.1 hd.1).2; rw [hd.2.2.2.2, sub_zero] at this; linarith
    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.rowRadius 11) := by
      unfold HalfRows.w368079
      rw [← (A.w504797 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 v887503.o).1]
      refine ((A.pl q).w995829 _ _).trans ?_
      rw [w058570.w527087, ← w058570.v050755, w903466.v039638, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.w861225 := hg.hi.trans (sub_le_self _ h.w169921.1)
    have w776187 := h.w057182 (i := 10) (j := 22) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.w368079 q m ω) (R.w368079 q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.rowRadius 11) := by
          nlinarith [mul_le_mul_of_nonneg_left w040236 w463900]
      _ ≤ K.w861225 * (7 * K.rowRadius 11) := by gcongr
      _ = 7 * (K.rowRadius 22 * K.J) := by rw [mul_left_comm, K.rowCost]
      _ ≤ K.w717789 10 * K.J := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [h.radius_le 22, h.w978070 22, w776187]) h.w705503.le
  · by_cases hω : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · refine .inr fun l => le_trans ?_ (congrArg (w499190 · l) (w695656 hs ω β hω)).le
      unfold w499190
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact add_le_add (delayed_le (K:=K) (dep:=dep) (τ:=τ) (w766202 K dep τ (β,false),j)) le_rfl
      · exact le_rfl
    · exact .inl (hz _ hω)

end FromGoodPrime

theorem primeDec {e_small H_supply : ℝ} {k_sym k_sym_fine : ℕ}
    (hu : ValidBase K) (supply : SupplyDec K e_small H_supply) (hp : K.w007501)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) = 5)
    (hτ_cub : ∑ β : w036615 dep, spikeCost β * (τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 78 / 5)
    (hk1 : 300 * ((K.Q : ℝ) ^ 16 * Real.sqrt K.Q) ≤ (2 : ℝ) ^ k_sym)
    (hk2 : 2 ^ (2 * k_sym) * 2 ≤ K.Q ^ 50)
    (hk3 : 2 * k_sym ≤ 10 * K.Q)
    (hk2_fine : 2 ^ (2 * k_sym_fine) * 2 ≤ K.Q ^ 50)
    (hk3_fine : 2 * k_sym_fine ≤ 10 * K.Q)
    (w867326 : List (ι → ℝ≥0)) (M : ℤ) (M_bound : ℕ)
    (w965095 : w867326.length ≤ K.Q) (hM : M ≠ 0)
    (hMb : (M_bound : ℝ) ≤ (K.Q : ℝ) ^ 2)
    (w625586 : |(M : ℝ)| ≤ Real.exp ((M_bound : ℝ) * K.J)) :
    ∃ a : PrimeLiftDec K dep τ k_sym k_sym_fine, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, (∀ l, ω l = τ l ∨ ω l = 0) → a.HasPoint ω := by
  have h22 : Fintype.card (w036615 dep) ≤ 22 := h16.trans (by decide)
  obtain ⟨R⟩ := rowsDec hu supply hs h22
  obtain ⟨q, m, hg, hdvd, w597636⟩ := goodDec hu hp hs R w867326 M M_bound w965095 hM hMb w625586
  obtain ⟨w354342, move, w399197, hoff⟩ := move_dec_of_good hu hs hg
  have w938749 (β : w036615 dep) : w719274 K dep (w766202 K dep τ (β, true)) + K.w544112 ≤
      w719274 K dep (w766202 K dep τ (β, false)) := by
    have htop := (w614258 hs (G.w036615.v153197 β)).2.1
    have : 0 ≤ (w183528 K τ (G.w036615.v153197 β) : ℝ) * K.w861225 := by
      have := hu.w026634; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.w705503; positivity
    change K.w544112 + K.w544112 ≤
      w719274 K dep (w473205 K dep β (w183528 K τ (G.w036615.v153197 β)))
    rw [w197139 β htop]
    linarith [hu.w169921.2.2.2.1]
  refine ⟨⟨q, R.v922057 q m, R.v761929, w719274 K dep ∘ w766202 K dep τ,
    fun l => m * w183528 K τ l, move, hg.mem, ((A.pl q).w453492 _ 0).2.1, R.w495615,
    fun _ => hu.size_mem _, w938749, w354342, w399197, fun z hz => (hoff z hz).2,
    h5, dist_o_dec hu hs h16 hτ_cub hg,
    fun y e hy he ht => (top_dec_of_good hu hs h16 h5.le hτ_cub hg hk1 hk2 hk3 y e hy he ht).trans
      (by have := hu.w978070 11; have := hu.w705503; have := w603083 y.w219048; gcongr; norm_num),
    top_dec_of_good hu hs h16 h5.le hτ_cub hg hk1 hk2 hk3,
    top_core_of_good hu hs h16 h5.le hτ_cub hg hk2_fine hk3_fine,
    lower_dec_of_good hu hs h16 hg,
    small_dec_of_good hu hs h16 h5.le hg⟩, hdvd, fun ω hω hτ =>
    ⟨R.w368079 q m ω, ((A.pl q).w453492 _ 0).2.1, point_dec_of_good hu hs h16 hg ω hτ (w597636 ω hω),
      fun z hz w465981 => point_move_dec hu hs hg ω z _ w465981 (hoff z hz).1⟩⟩

end PrimeConstruction
end ErdosWoods.Three.Decoupled
