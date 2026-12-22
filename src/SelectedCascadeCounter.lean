import SelectedCascadeRotation
/-! Lifting the archimedean estimates to the common polynomial tape. -/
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


variable [IsGalois ℚ K] {κ T : ℝ}

theorem evaluate_quote (a : data g v α r ε M H q)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1)
    (hw : On g α r H (τ.comp e) w)
    (hn : 1 ≤ (n:ℝ))
    (hc : (ofData a).Enclosed e (mirror (InfinitePlace.mk (τ.comp e)))
      (surface g α r H n (τ.comp e)) (charge P Δ α) h)
    (j : Turn P q) (x : P.Assign n) (k : Powers P n) :
    ‖eval₂Hom τ (rotate hz hq Δ τ w j) ((ofData a).joint e (mirror (InfinitePlace.mk (τ.comp e)))
      MvPolynomial.C MvPolynomial.X h x k)‖ ≤ exp (quote e τ w hz hq g α ε j x) := by
  let w₁ := rotate hz hq Δ τ w j
  have hw₁ := hw.turn τ hz hq j
  have hC : (eval₂Hom τ w₁).comp MvPolynomial.C = τ :=
    RingHom.ext (eval₂Hom_C τ w₁)
  have hX : (eval₂Hom τ w₁) ∘ MvPolynomial.X = w₁ :=
    _root_.funext (eval₂Hom_X' τ w₁)
  rw [mapped, hC, hX]
  exact (ofData a).bound e _ τ w₁ hn hc hw₁ hw₁.marks k x (tested e τ a hf hr hr' hw₁ x)


variable {S : InfinitePlace K → Sheet (board P Δ) N}

def install (a : ∀ z, data (S z) v α r ε M H q) (z : InfinitePlace K) :=
  ofData (a z)

def gauges (S : InfinitePlace K → Sheet (board P Δ) N) (α r : ℝ) (σ : K →+* ℂ) :=
  radii (S (InfinitePlace.mk σ)) α r

def ceiling (S : InfinitePlace K → Sheet (board P Δ) N) (n : ℕ) (ε : ℝ)
    (y : (K →+* ℂ) → D → ℝ) (σ : K →+* ℂ) := bill (S (InfinitePlace.mk σ)) n ε σ (y σ)

theorem funded (a : ∀ z, data (S z) v α r ε M H q)
    (hd : Dedicated P Δ) (hk : 0 < κ)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1) (he : 0 < ε)
    (hn : 0 < (n:ℝ)) {y : (K →+* ℂ) → D → ℝ}
    (hy : ∀ (σ : F →+* ℂ) d, ∑ t, exp (2 * P.radius (σ.comp e) d t) *
      (𝔼 x, ‖σ (P.coefficient e true n d t x)‖ ^ 2) ≤ y (σ.comp e) d)
    (hc : ∀ σ : K →+* ℂ, (install a (InfinitePlace.mk σ)).Enclosed e
      (mirror (InfinitePlace.mk σ)) (surface (S (InfinitePlace.mk σ)) α r H n σ)
      (charge P Δ α) h)
    (hh : Nat.card (P.Assign n) ≤ h) :

    (give e (install a) T h hd.toFull hh).Costed e
      (atmosphere P α (gauges S α r) T H e hn hk) (ceiling S n ε y) (spin P hz hq Δ n) := by
  intro τ z hw
  let σ := τ.comp e
  let g := S (InfinitePlace.mk σ)
  have h' : On g α r H σ z := by
    intro i
    rw [hw,atmosphere,Beam.radius]
    rcases i with (_|⟨d,t⟩|⟨d,k⟩) <;> rfl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.cast_pos.mp hn
  exact ⟨quote e τ z hz hq g α ε,quote_pos e τ z hz hq h' hr hr' he,
    evaluate_quote e τ z hz hq (a _) hf hr hr' h' hn' (hc σ),
    quote_mean e τ z hz hq (a _) hf hr hr' h' (hy τ)⟩

#print axioms funded
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
