import SelectedCascadeContour
/-! Turn-averaged costs on the simultaneous contour. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (τ : F →+* ℂ) (w : Port P n → ℂ) {α : ℝ}
open Hermite

variable {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)

variable {r ε M : ℝ} {H h : ℕ} {g : Sheet (board P Δ) N}
  {σ : K →+* ℂ}


def quote (g : Sheet (board P Δ) N) (α ε : ℝ) (j : Turn P q) (x : P.Assign n) : ℝ :=
  let w₁ := rotate hz hq Δ τ w j
  (n:ℝ) * (g.price (pins Δ w₁) (srcs e τ Δ x) + ε) / 2 +
    overhead Δ (cells P n) + idleCost e τ w₁ Δ α x

theorem quote_pos (hw : On g α r H (τ.comp e) w)
    (hr : 0 < r) (hr' : r < 1) (he : 0 < ε)
    (j : Turn P q) (x : P.Assign n) : 0 ≤ quote e τ w hz hq g α ε j x := by
  have hrim := (hw.turn τ hz hq j).rim hr hr'
  have ht := g.nonnegative hrim (srcs e τ Δ x)
  have ho := (overhead_pos (D:=Δ) (width P n)).le
  rw [quote]
  apply add_nonneg (add_nonneg _ ho)
  · exact sum_nonneg fun d _ => by have := P.weight_pos d; positivity
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg ht he.le)) (by norm_num)

include hz hq in
theorem marked_mean (a : data g v α r ε M H q)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1)
    (hw : On g α r H (τ.comp e) w) :
    (𝔼 j : Turn P q, 𝔼 x : P.Assign n,
      g.price (pins Δ (rotate hz hq Δ τ w j)) (srcs e τ Δ x)) ≤
    2 * Noise.adjusted g.toGauge (clean P Δ (τ.comp e)) n + ε := by
  let _ : NeZero q := ⟨hq.ne'⟩

  rw [←sample e τ g n, show ∀ x : ℝ, (2:ℝ)*(x/2) = x from fun _ => by ring,
    expect_comm]
  have he : (𝔼 x : P.Assign n, (g.toGauge.value (srcs e τ Δ x) + ε)) =
      (𝔼 x : P.Assign n, g.toGauge.value (srcs e τ Δ x)) + ε := by
    rw [expect_add_distrib,Fintype.expect_const]
  rw [←he]
  apply expect_le_expect
  intro x _
  rw [←univ_product_univ,expect_product]
  simp_rw [spin_pins,Fintype.expect_const]
  exact a.mean (τ ζ) (hz.map_of_injective τ.injective) _ (hw.rim hr hr') _ (fits e τ hf x)


def bill (g : Sheet (board P Δ) N) (n : ℕ) (ε : ℝ) (σ : K →+* ℂ) (y : D → ℝ) :=
  (n:ℝ) * (Noise.adjusted g.toGauge (clean P Δ σ) n + ε +
    ∑ d ∈ Δᶜ, P.weight d / 2 * y d) + overhead Δ (cells P n)

theorem quote_mean (a : data g v α r ε M H q)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1)
    (hw : On g α r H (τ.comp e) w)
    {y : D → ℝ}
    (hg : ∀ d, ∑ t, exp (2 * P.radius (τ.comp e) d t) *
      (𝔼 x, ‖τ (P.coefficient e true n d t x)‖ ^ 2) ≤ y d) :
    (𝔼 j : Turn P q, 𝔼 x, quote e τ w hz hq g α ε j x) ≤
      bill g n ε (τ.comp e) y := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hi : (𝔼 j : Turn P q, 𝔼 x, idleCost e τ (rotate hz hq Δ τ w j) Δ α x) ≤
      n * ∑ d ∈ Δᶜ, P.weight d / 2 * y d := by
    rw [←univ_product_univ,expect_product]
    refine (expect_le_expect fun i _ => idle_mean e τ w hz hq hw.ordinary hg i).trans ?_
    rw [Fintype.expect_const]
  have hm := marked_mean e τ w hz hq a hf hr hr' hw
  simp only [quote,bill,expect_add_distrib,Fintype.expect_const,div_eq_mul_inv,
    ←mul_expect,←expect_mul] at hm hi ⊢
  linarith only [hi,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

#print axioms quote_mean
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
