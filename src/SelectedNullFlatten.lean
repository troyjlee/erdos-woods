import SelectedNullProfile

/-!
# Averaging one argument of a polarized frequency form

For an arbitrary test, add up the orders on each of the two hands
and double the result. This clears the denominator in the conditional
average. Every coefficient constant on each hand sees the same test
up to multiplication by the group order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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


variable (z : Weight A E)

def flatten (b : Bool) (I : A.Piece) :=
  ∑ g, if r.shade g = b then 2*z g I else 0

omit [IsGalois ℚ E] in
theorem flatten_bound {M : ℕ} (h : ∀ g I, z g I ≤ M) (b : Bool) (I : A.Piece) :
    r.flatten A z b I ≤ Fintype.card Gal(E/ℚ) * (2*M) := by
  rw [flatten, ← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun g _ => ?_
  split
  · exact Nat.mul_le_mul_left _ (h g I)
  · exact Nat.zero_le _

omit [IsGalois ℚ E] in
theorem flatten_eq (I : A.Piece) (g : Gal(E/ℚ)) :
    (r.flatten A z (r.shade g) I:ℝ) =
      ∑ h, (1+r.color g*r.color h)*(z h I:ℝ) := by
  rw [flatten,Nat.cast_sum]
  refine sum_congr rfl fun h _ => ?_
  cases hg : r.shade g <;> cases hh : r.shade h <;> norm_num [color,hg,hh]

theorem flat_sum (I : A.Piece) {K : Gal(E/ℚ) → ℝ}
    (hk : ∀ g h, r.shade g = r.shade h → K g = K h) :
    (∑ g, (r.flatten A z (r.shade g) I:ℝ) * K g) =
      Fintype.card Gal(E/ℚ) * ∑ g, (z g I:ℝ)*K g := by
  simp_rw [r.flatten_eq A z,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have he (g : Gal(E/ℚ)) : (1+r.color g*r.color h)*(z h I:ℝ)*K g =
      (1+r.color g*r.color h)*((z h I:ℝ)*K h) := by
    by_cases H : r.shade g = r.shade h
    · rw [hk _ _ H,mul_assoc]
    cases hg : r.shade g <;> cases hh : r.shade h <;> norm_num [hg,hh] at H <;>
      norm_num [color,hg,hh]
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,← sum_mul,r.color_zero,sum_const,card_univ,
    nsmul_eq_mul,mul_one,zero_mul,add_zero]

theorem flat_board (K : Gal(E/ℚ) → A.Piece → ℝ)
    (hk : ∀ g h, r.shade g = r.shade h → ∀ I, K g I = K h I) :
    (∑ g, ∑ I, (r.strands A (r.flatten A z) g I:ℝ) * K g I) =
      Fintype.card Gal(E/ℚ) * ∑ g, ∑ I, (z g I:ℝ)*K g I := by
  rw [sum_comm,sum_comm (f:=fun g I => (z g I:ℝ)*K g I),mul_sum]
  exact sum_congr rfl fun I _ => r.flat_sum A z I (fun g h e => hk g h e I)

variable {X : Type} [Add X]

def delta (F : X → ℝ) (x y : X) : ℝ := F (x+y) - F x - F y

def Flat (F : Weight A E → ℝ) :=
  delta F (r.strands A w) (r.strands A (r.flatten A z)) =
    Fintype.card Gal(E/ℚ) * delta F (r.strands A w) z

omit [IsGalois ℚ E] in
theorem flat_add {F G : Weight A E → ℝ} (hf : r.Flat A w z F) (hg : r.Flat A w z G) :
    r.Flat A w z (fun x => F x + G x) := by
  unfold Flat delta at *
  linear_combination hf + hg

omit [IsGalois ℚ E] in
theorem flat_smul (c : ℝ) {F : Weight A E → ℝ} (hf : r.Flat A w z F) :
    r.Flat A w z (fun x => F x * c) := by
  unfold Flat delta at *
  linear_combination c * hf

omit [IsGalois ℚ E] in
theorem flat_sum_of {α : Type} (L : Finset α) {G : α → Weight A E → ℝ}
    (hs : ∀ i ∈ L, r.Flat A w z (G i)) :
    r.Flat A w z (fun x => ∑ i ∈ L, G i x) := by
  unfold Flat delta at *
  simp only [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl hs

#print axioms flat_board
end ErdosWoods.Comparison.Orders.Radicals
