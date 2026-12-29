import Three.Decoupled.Supply
import P.M61457

/-!
# Delaying the second component of the two-step ramp

At height i>0 the second type of ramp has weights (1,i−1), giving
terminal Gram pairing 2i−1. Its initial weight is zero, so the ramp
and its extension agree. We account for the terminal loss explicitly.
The declarations for the two families of rows are adapted from Project 11,
P.M97351, under the Apache License 2.0.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : w444176 d 2) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def lag (o i : ℕ) (j : Fin 2) : ℝ≥0 :=
  if o = 1 then
    match i with
    | 0 => 0
    | k+1 => if j = 0 then 1 else k
  else w646265 o i j

theorem lag_le (o i : ℕ) (j : Fin 2) : lag o i j ≤ w646265 o i j := by
  by_cases h : o = 1
  · subst o
    cases i <;> fin_cases j <;> norm_num [lag, w646265]
  · simp [lag, h]

def rampHalf (x : w480783 K dep × Fin 2) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1.1) then
    lag (G.w036615.v879376 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def delayed : w028244 K dep × Fin 2 → ℝ≥0
  | (.inl x, j) => rampHalf K dep τ (x, j)
  | (.inr _, _) => 0

def extended : w028244 K dep × Fin 2 → ℝ≥0
  | (.inl x, j) => rampHalf K dep τ (x, j)
  | (.inr (β, false), j) => lag (G.w036615.v879376 β) 0 j
  | (.inr (_, true), _) => 0

structure HalfRows where
  I : Finset v642603
  I' : Finset v642603
  Z : w028244 K dep → w226370
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  w821279 : Disjoint I I'
  w279447 : ∀ x, DependsOn (Z (.inl x)) (I : Set v642603)
  w993046 : ∀ x, DependsOn (Z (.inr x)) (I' : Set v642603)
  w024166 : w265253 Z (w719274 K dep) 0
  w495615 : w265253 (Z ∘ w766202 K dep τ) (w719274 K dep ∘ w766202 K dep τ) 0
  w370594 : K.w876224 (Z ∘ Sum.inl) (rampHalf K dep τ) y₀ (K.rowRadius 11) 100 1
  w595336 : K.w876224 Z (delayed K dep τ) y₀ (K.rowRadius 11) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (extended K dep τ) yp (K.rowRadius 11) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.rowRadius 11) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.rowRadius 11) 100 1

variable {K dep τ}

def HalfRows.v761929 (R : HalfRows K dep τ) : w536022 dep → w226370 := R.Z ∘ w766202 K dep τ

def HalfRows.v922057 (R : HalfRows K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).v885041 ((m : ℝ≥0) • R.y₀)

def HalfRows.w368079 (R : HalfRows K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).v885041 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure HalfGood (R : HalfRows K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.w473136
  pos : 0 < m
  lo : K.w861225 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.w861225 - K.w544112
  step : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ w183528 K τ (G.w036615.v153197 β) →
    w110946 (A := A) (q := q) R.Z ((A.pl q).v885041 ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (w473205 K dep β (i + 1))
        (v (w473205 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (w473205 K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11))

def HalfRows.w489553 (R : HalfRows K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η


open private w851190 w476290 from P.M74046

theorem delayed_step (hs : w554842 K dep τ) (β : w036615 dep) (i : ℕ) :
    w004246 (lag (G.w036615.v879376 β) (i+1)) (lag (G.w036615.v879376 β) i) := by
  by_cases h : G.w036615.v879376 β = 1
  · rw [h]
    intro l
    by_cases low : l < 2
    · interval_cases l <;> cases i <;> norm_num [w499190, Fin.sum_univ_two, lag] <;>
        first | exact div_le_div_of_nonneg_right (by norm_num) (by positivity) | grind
    · have h1 : ¬l ≤ 1 := by omega
      have h0 : ¬l ≤ 0 := by omega
      have h2 : l ≠ 0 := by omega
      simp [w499190, Fin.sum_univ_two, h0, h1, h2]
  · have eq (i : ℕ) : lag (G.w036615.v879376 β) i = w646265 (G.w036615.v879376 β) i := by
      funext j; simp [lag,h]
    rw [eq,eq]; exact w031312 hs β i

theorem delayed_index (hs : w554842 K dep τ) (β : w036615 dep) {i : ℕ}
    (hi : i ≤ w183528 K τ (G.w036615.v153197 β)) (j : Fin 2) :
    extended K dep τ (w473205 K dep β i, j) = lag (G.w036615.v879376 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [w476290 β (Nat.le_of_succ_le_succ (hi.trans (w614258 hs _).2.1))]
    exact ite_eq_left hi

theorem delayed_end (hs : w554842 K dep τ) (β : w036615 dep) (j : Fin 2) :
    delayed K dep τ (w766202 K dep τ (β, false), j) =
      lag (G.w036615.v879376 β) (w183528 K τ (G.w036615.v153197 β)) j := by
  obtain ⟨i, hi, hf⟩ := w851190 (K := K) hs.w814941 β
  rw [hf, hi]
  exact ite_eq_left hi.ge

theorem delayed_le (x : w028244 K dep × Fin 2) :
    delayed K dep τ x ≤ w403962.w816080.w507064 K dep τ x := by
  rcases x with ⟨a|a,j⟩
  · simp only [delayed, w403962.w816080.w507064, rampHalf, w403962.w816080.w575901]
    split_ifs
    · exact lag_le _ _ _
    · exact le_rfl
  · exact le_rfl

theorem extended_le (x : w028244 K dep × Fin 2) :
    extended K dep τ x ≤ w403962.w816080.w717301 K dep τ x := by
  rcases x with ⟨a|⟨a,_|_⟩,j⟩
  · exact delayed_le (.inl a,j)
  · exact lag_le _ _ _
  · exact le_rfl


theorem norm_delayed (K : w444176 d 2) (dep : ι → ℕ) (τ : ι → ℝ≥0) :
    w982958.w530450 K.level (delayed K dep τ) 0 ≤
      w982958.w530450 K.level (w507064 K dep τ) 0 := by
  unfold w982958.w530450 w982958.w028521
  simp only [Pi.zero_apply,NNReal.coe_zero,sub_zero]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  have hk : 0 ≤ v376252 _ 2 K.level.κ i j := by
    have := K.level.w963999
    unfold v376252; split_ifs <;> positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast delayed_le (K:=K) (dep:=dep) (τ:=τ) i) hk)
    (by exact_mod_cast delayed_le (K:=K) (dep:=dep) (τ:=τ) j) (by positivity) (by positivity)

theorem gram_end (hs : w554842 K dep τ) (β : w036615 dep) (j : Fin 2)
    (hj : (j:ℕ) = G.w036615.v879376 β) :
    (((j:ℕ):ℝ)+1)*K.level.κ*(w183528 K τ (G.w036615.v153197 β):ℝ) -
      (if j = 1 then K.level.κ else 0) =
      ∑ y', v376252 (w028244 K dep) 2 K.level.κ
        (w766202 K dep τ (β,false),j) y' * (delayed K dep τ y' : ℝ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [v376252,delayed_end hs, Fin.sum_univ_two, ←hj]
  generalize he : w183528 K τ (G.w036615.v153197 β) = i
  have hi := (w614258 hs (G.w036615.v153197 β)).1
  rw [he] at hi
  cases i with
  | zero => omega
  | succ i => fin_cases j <;> norm_num [lag,w646265]; ring

/-- Uncompensated terminal coordinates in the first column only. -/
def lost {dep : ι → ℕ} (s : w036615 dep → ℝ≥0) : ℝ :=
  ∑ β, if G.w036615.v879376 β = 1 then (s β : ℝ) else 0

theorem lost_nonneg {s : w036615 dep → ℝ≥0} : 0 ≤ lost s := by
  apply Finset.sum_nonneg
  intro β _
  split <;> positivity

@[simp] theorem lost_zero : lost (0 : w036615 dep → ℝ≥0) = 0 := by simp [lost]

theorem lost_sum (s t : w036615 dep → ℝ≥0) :
    (∑ p, (G.wt (n:=2) dep s t p : ℝ) * (if p.1.2 = false ∧ p.2 = 1 then (1:ℝ) else 0)) = lost s := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [G.wt, Fin.sum_univ_two, eq_comm]
  split <;> simp_all

end ErdosWoods.Three.Decoupled
