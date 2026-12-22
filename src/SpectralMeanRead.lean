import SpectralTensorChart
import SpectralCommonShift

/-!
# The selected upper bounds and the matching common lower bound in letter sums
-/

set_option autoImplicit false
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

def Face.score (F : Face M A P symbol penalty H B) (v : ℝ) :=
  ∑ i, F.depth i * (v + F.profit i)

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

def meanRead {R : Type} [Fintype R] [DecidableEq R] (r : R → α) (t N u z : ℝ)
    (W : Matrix R R (𝓞 K)) (a : R → ℝ) :=
  𝔼 j, D.readAt p b V β A₀ x hh Z G r t N u z (moduli j) W a

def meanResidual (K : Type) [Field K] [NumberField K] (penalty : α → ℝ)
    (n : ℕ) (w : ℝ) (moduli : J → ℕ) :=
  𝔼 j, residual K penalty n w (moduli j)

theorem score_eq (w : ℝ) :
    Fintype.card α * (𝔼 j, charge F n w (moduli j)) =
      F.score (meanResidual K penalty n w moduli) := by
  have hα : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (j : J) : Fintype.card α * charge F n w (moduli j) =
      ∑ i, F.depth i * (residual K penalty n w (moduli j) + F.profit i) := by
    rw [charge,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ hα]
  rw [Finset.mul_expect]
  simp only [he,expect_sum_comm,←Finset.mul_expect,expect_add_distrib,expect_const univ_nonempty]
  rfl

omit [Nonempty m] in
theorem Wins.upper (hwin : D.Wins p V β A₀ x hh Z G moduli hb hH t N u w z E) :
    D.meanRead p b V β A₀ x hh Z G moduli id t N u z F.op F.depth ≤
      F.score (meanResidual K penalty n w moduli) + Fintype.card α * E := by
  have he := mul_le_mul_of_nonneg_left (hwin b F) (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))
  rw [mul_add,score_eq,Finset.mul_expect] at he
  simp only [chart_difference] at he
  exact he

variable {V} {S y : ℝ} (htight : Tight β A₀ x hh Z G moduli symbol penalty H B t N u w S)
    (C : Config V symbol penalty H B n c)

include htight hb hH
omit [Nonempty m] in
theorem Tight.lower (ha : 0 ≤ y) (ha' : y ≤ ρ) (hr : 0 < ρ)
    (hz : ρ ≤ z) (hu : z+y+ρ+n*H ≤ u) :
    Fintype.card α * (y * (meanResidual K penalty n w moduli - finrank ℚ K * 𝔼 i, penalty i)
      - 2*S*y/ρ) ≤ C.meanRead p b V β A₀ x hh Z G moduli id t N u z 1 (fun _ => y) := by
  let C' := C.push p b (Face.identity hb hH)
  have hl (j : J) := mul_le_mul_of_nonneg_left
    (Tight.shift (p.val+1) β A₀ x hh Z G moduli htight C' ha ha' hr hz hu j)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))
  have hs := expect_le_expect (s:=univ) (fun j _ => hl j)
  simp only [C',chart_shift,←Finset.mul_expect,expect_sub_distrib,expect_const univ_nonempty] at hs
  exact hs

#print axioms Wins.upper
#print axioms Tight.lower

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
