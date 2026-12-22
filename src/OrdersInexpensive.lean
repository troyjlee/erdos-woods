import OrdersAir

/-! # Uniformly small old-marker charges -/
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

namespace Book
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε)

open Filter
variable (P : Operation K D s χ) {ρ : ℝ}


omit [Fintype α] in
theorem shift_bound {e : ℝ} (hp : 0 < e) :
    ∃ y : ℝ, 0 < y ∧ ∀ (w : χ → ℝ) (κ : ℝ), 0 < κ →
      (∀ i, κ / exp (w (B.spot i)) ≤ y) →
      Shift P.place κ e P.r (B.family S w he) := by
  let c (i : B.Index) := -log (P.place.abv ((S.label (B.spot i))⁻¹ •
    P.r (S.leaf (B.spot i)) : 𝓞 K))
  let d (i : B.Index) := (neutral S he (B.spot i)).lo * e
  have hd (i) : 0 < d i := mul_pos (Band.pos _) hp
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => c i / d i)).bddAbove
  obtain ⟨y,hy,h⟩ := small_multiple (a:=C) zero_lt_one
  refine ⟨y,hy,?_⟩
  intro w κ hκ hw i
  change κ * c i ≤ (S.physical w he (B.spot i)).lo * e
  rw [translated,Band.lo_scale,mul_assoc]
  change κ * c i ≤ exp (w (B.spot i)) * d i
  have hc : c i ≤ C * d i := (div_le_iff₀ (hd i)).mp (hC (Set.mem_range_self i))
  by_cases h₀ : 0 ≤ C
  · have hm := (mul_le_mul_of_nonneg_left (hw i) h₀).trans h
    rw [← mul_div_assoc,div_le_iff₀ (exp_pos _),one_mul,mul_comm C] at hm
    refine (mul_le_mul_of_nonneg_left hc hκ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (hd i).le
  · exact (mul_nonpos_of_nonneg_of_nonpos hκ.le <|
      hc.trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h₀).le (hd i).le)).trans
      (mul_pos (exp_pos _) (hd i)).le

omit [Fintype α] [Nonempty X] in
theorem fee_bound (R : α → Raw K b A q) (t : ℝ) (hp : 0 < ρ) :
    ∃ y : ℝ, 0 < y ∧ ∀ (w : χ → ℝ) (κ : ℝ), 0 < κ →
      (∀ i, κ / exp (w (B.spot i)) ≤ y) →
      κ * ((marks R (B.family S w he) t).fee / P.place.place.weight) ≤ ρ := by
  have hv := P.place.place.weight_pos
  obtain ⟨y,hy,h⟩ := small_multiple (a:=∑ i, |B.cellFee S he R t i|) (mul_pos hp hv)
  refine ⟨y,hy,?_⟩
  intro w κ hκ hw
  rw [← mul_div_assoc,div_le_iff₀ hv,fee_eq,Finset.mul_sum]
  rw [Finset.sum_mul] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [←mul_div_assoc,mul_comm κ,mul_div_assoc]
  exact mul_le_mul (le_abs_self _) (hw i) (div_pos hκ (exp_pos _)).le (abs_nonneg _)

omit [Fintype α] [Nonempty X] in
theorem inexpensive (R : α → Raw K b A q) (t : ℝ) (hp : 0 < ρ)
    (h : ∀ i, ∀ z ∈ P.cells, S.pos z < S.pos (B.spot i)) :
    ∀ᶠ g : ℝ in atTop, ∀ w : χ → ℝ, S.Spaced g w →
      ∃ κ e, 0 < κ ∧ P.Below S w he κ t ∧ 0 ≤ e ∧
        Shift P.place κ e P.r (B.family S w he) ∧
        budget q b (B.family S w he) e +
          κ * ((marks R (B.family S w he) t).fee / P.place.place.weight) ≤ ρ := by
  obtain ⟨e,h₀,he'⟩ := small_multiple
    (a:=(Fintype.card b:ℝ) * (I.mass * B.padded S (ε:=ε))) (half_pos hp)
  obtain ⟨y,hy,h₁⟩ := B.shift_bound S he P h₀
  obtain ⟨z,hz,h₂⟩ := B.fee_bound S he P R t (half_pos hp)
  filter_upwards [B.scale S he P t (lt_min hy hz) h] with g hg
  intro w hw
  obtain ⟨κ,hk,hb,hc⟩ := hg w hw
  refine ⟨κ,e,hk,hb,h₀.le,h₁ w κ hk (fun i => (hc i).trans (min_le_left _ _)),?_⟩
  rw [B.budget_eq]
  have hh := h₂ w κ hk fun i => (hc i).trans (min_le_right _ _)
  linarith only [he',hh]

#print axioms inexpensive
end Book
end ErdosWoods.Comparison.Orders.Tree
