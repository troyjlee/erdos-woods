import OrdersRates

/-! # Total amplification of a schedule, separating the common level width -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

omit [DecidableEq α] [Fintype α] in
theorem mass_sum (i : α) :
    mass M (multiplicity A symbol) i = ∑ j, marked M A j (symbol i) :=
  load_weight (M:=M) (A:=A) (sym:=fun i (_ : Fin 1) => symbol i) 0 i

omit [DecidableEq α] [Fintype α] in
theorem path_product (row : Fin n → α) (pick : Fin n → Fin c) (j : s.Leaf) :
    log (factor (V.path β (timeline symbol pick h row)) j) =
      ∑ a ∈ active n h, log (V.scale j (symbol (row a))) := by
  rw [←toFinset_levels,List.sum_toFinset _ levels_pairwise.nodup,timeline]
  generalize levels n h = l
  induction l with
  | nil => simp [path,factor]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons]
    erw [show V.path β ((a,pick a,symbol (row a)) :: _) =
      V.level a (pick a) (symbol (row a)) β ++
        V.path β (l.map fun i => (i,pick i,symbol (row i))) from rfl,
      factor_append,Nat.cast_mul,log_mul,ih,V.level_factor]
    · exact_mod_cast (factor_pos _ _).ne'
    · exact_mod_cast (factor_pos _ _).ne'

omit [DecidableEq α] [Fintype α] in
theorem one_bound [IsGalois ℚ K] (hd : 0 ≤ δ) (i : α) :
    (∑ j, log (V.scale j (symbol i))) ≤
      V.totalWidth / finrank ℚ K + mass M (multiplicity A symbol) i / finrank ℚ K +
        Fintype.card s.Leaf * ((k:ℝ)*δ) := by
  have h₁ := sum_le_sum (s:=univ) fun j _ => (V.accurate j (symbol i)).2
  have hd' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (symbol i).isLt)) hd)
      (Nat.cast_nonneg (α:=ℝ) (finrank ℚ K)))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card s.Leaf))
  have hn : (0:ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [mass_sum,totalWidth]
  rw [←Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h₁
  field_simp
  linarith only [h₁,hd']

#print axioms one_bound
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
