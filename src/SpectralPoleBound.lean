import SpectralPoleSort

/-!
# Uniform quadratic bound on both new cross terms
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))



open Trace
variable {d : ℕ}
omit [IsGalois ℚ E] in
theorem pole_bound (a b : Board E A → ℕ) {L : ℝ}
    (o : Null.Outer A D H N) (hl : L ≤ H) (ha : TestCore A (Function.curry a) L)
    (hx : ∀ x, a x ≤ d) (hy : ∀ x, b x ≤ d) :
    polePair A a b ≤ cushion E D H * (d:ℝ)^2 := by
  have hm : boardMass A (Function.curry b) ≤ (d:ℝ) * Fintype.card Gal(E/ℚ) :=
    weighted_width A _ (fun n => (n:ℝ)) (Nat.cast_nonneg _)
      (fun g i => by exact_mod_cast hy (g,i))
  have hp : 0 ≤ boardMass A (Function.curry b) :=
    sum_nonneg fun g _ => sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) i.val.width_pos.le
  have hg : (Fintype.card Gal(E/ℚ):ℝ) ≠ 0 := by positivity
  have hu : polePair A a b ≤ Fintype.card Gal(E/ℚ)*(D:ℝ)*H*(d:ℝ)^2 := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (length_bound A (Function.curry a) o ha hl (fun g i => hx (g,i)))
        hm hp (by positivity)) (Nat.cast_nonneg (Fintype.card Gal(E/ℚ)))).trans ?_
    push_cast
    exact le_of_eq (by field_simp)
  have hr : 0 ≤ reserve E D H :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => bar_pos ..)
  have hf : 0 ≤ fullDifferent E := different_positive _ _
  exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity :
    0 ≤ reserve E D H + fullDifferent E / 2 * Fintype.card Gal(E/ℚ))) (sq_nonneg _))

variable {R : ErdosWoods.Comparison.Four.Spectral.Ratio}
  {B : Layout s} {t₀ : B.Piece → ℕ} {m K Z C : ℕ}
  {V : Settings B t₀ m K d Z C}
  {r₀ : Radicals R.value E}
  {q b : Board E A → ℕ}

omit [IsGalois ℚ E] in
theorem twin_poles (o : Null.Outer A D H N) (hl : B.domain.hi ≤ H)
    (h : (V.extension r₀ A).Twin q b) :
    polePair A (excessPair A q b) (excessPair A b q) ≤ cushion E D H * (d:ℝ)^2 ∧
    polePair A (excessPair A b q) (excessPair A q b) ≤ cushion E D H * (d:ℝ)^2 := by
  have hp (i : A.Piece) (hi : B.domain.hi ≤ i.val.lo) (g : Gal(E/ℚ)) : q (g,i) = b (g,i) :=
    h.away _ (not_lt_of_ge hi)
  have hq (x : Board E A) : excessPair A q b x ≤ d := by
    have := h.near x
    unfold excessPair; omega
  have hb (x : Board E A) : excessPair A b q x ≤ d := by
    have := h.near x
    unfold excessPair; omega
  constructor
  · exact pole_bound A _ _ o hl (fun i hi g => Nat.sub_eq_zero_of_le (hp i hi g).le) hq hb
  · exact pole_bound A _ _ o hl (fun i hi g => Nat.sub_eq_zero_of_le (hp i hi g).ge) hb hq

#print axioms twin_poles
end ErdosWoods.Comparison.Orders.Radicals
