import OrdersBookFee

/-!
# Separating new and old frequencies

At a sufficiently large gap one positive-scale comparison can recover
all new digits while making the old markers arbitrarily inexpensive.
The gap is independent of the absolute translation of the schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}


namespace Schedule.Cells
variable (S : Cells K s χ)

/-- Relative order is the only constraint on the timing here. -/
def Spaced (g : ℝ) (w : χ → ℝ) :=
  ∀ i j, S.pos i < S.pos j → w i + g ≤ w j

theorem Spaced.mono {S : Cells K s χ} {g g' : ℝ} {w : χ → ℝ}
    (hw : S.Spaced g w) (h : g' ≤ g) : S.Spaced g' w :=
  fun i j hij => (add_le_add_right h _).trans (hw i j hij)

end Schedule.Cells

namespace Book
open Filter Topology
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε)

omit [Fintype α] in
theorem gap {g : ℝ} (hw : S.Spaced g w)
    (h : ∀ i, ∀ z ∈ P.cells, S.pos z < S.pos (B.spot i)) :
    ∃ a : ℝ, (∀ z ∈ P.cells, w z ≤ a) ∧ ∀ i, a + g ≤ w (B.spot i) := by
  by_cases hp : P.cells.Nonempty
  · obtain ⟨z,hz,hm⟩ := P.cells.exists_max_image w hp
    exact ⟨w z,hm,fun i => hw _ _ (h i z hz)⟩
  · obtain ⟨a,ha⟩ := (Set.finite_range (fun i => w (B.spot i))).bddBelow
    exact ⟨a-g,fun z hz => False.elim (hp ⟨z,hz⟩),fun i => by
      rw [sub_add_cancel]
      exact ha (Set.mem_range_self i)⟩

theorem small_multiple {a b : ℝ} (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ a*c ≤ b := by
  refine ⟨b/(|a|+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self a).trans (le_add_of_nonneg_right
    zero_le_one)) hb.le).trans_eq (mul_comm _ _)

omit [Fintype α] in
theorem scale (P : Operation K D s χ) (t : ℝ) {y₀ : ℝ} (hpos : 0 < y₀)
    (h : ∀ i, ∀ z ∈ P.cells, S.pos z < S.pos (B.spot i)) :
    ∀ᶠ g : ℝ in atTop, ∀ w : χ → ℝ, S.Spaced g w →
      ∃ κ, 0 < κ ∧ P.Below S w he κ t ∧ ∀ i, κ / exp (w (B.spot i)) ≤ y₀ := by
  have hz := Real.log_pos P.place.one_lt_step
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z : P.cells =>
    (neutral S he z).hi * t / log P.place.step)).bddAbove
  let c := max C 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (log (c / y₀))] with g hg
  intro w hw
  obtain ⟨a,hi,lo⟩ := B.gap S w hw h
  refine ⟨exp a * c, by positivity, ?_, ?_⟩
  · intro z hZ
    rw [translated,Band.hi_scale,mul_assoc,mul_assoc]
    have hbound : (neutral S he z).hi * t ≤ c * log P.place.step :=
      (div_le_iff₀ hz).mp ((hC (Set.mem_range_self ⟨z,hZ⟩)).trans (le_max_left C 1))
    exact (mul_le_mul_of_nonneg_left hbound (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hi _ hZ)) (mul_pos hc hz).le)
  · intro i
    rw [div_le_iff₀ (exp_pos _),mul_comm y₀]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (lo i)) hpos.le)
    rw [exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mp
      ((log_le_iff_le_exp (div_pos hc hpos)).mp hg)) (exp_pos a).le

#print axioms scale
end Book
end ErdosWoods.Comparison.Orders.Tree
