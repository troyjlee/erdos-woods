import SelectedCascadeTrialMean
/-! The common choice of radii at every complex embedding. -/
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


abbrev data (g : Sheet (board P Δ) N) (v : FinPlace K) (α r ε M : ℝ) (H q : ℕ) :=
  g.Programmed (put v ℂ) r (charge P Δ α) ε M H q

def ofData (a : data g v α r ε M H q) : Bank P Δ v := ⟨a.kit,a.sparse⟩

def radii (g : Sheet (board P Δ) N) (α r : ℝ) (i : Point Δ N) :=
  log (g.radius r (charge P Δ α) i)

def surface (g : Sheet (board P Δ) N) (α r : ℝ) (H n : ℕ) (σ : K →+* ℂ) :
    Port P n → ℝ
  | none => exp (-(H:ℝ))
  | some (.inl ⟨d,t⟩) => exp (rays P α σ (radii g α r) d t)
  | some (.inr ⟨d,k⟩) => exp (-(n:ℝ)*pen (P.weight d * exp (-2*α)) n k.val)

def On (g : Sheet (board P Δ) N) (α r : ℝ) (H : ℕ) (σ : K →+* ℂ) (w : Port P n → ℂ) :=
  ∀ i, ‖w i‖ = surface g α r H n σ i

variable {w}
omit [CharZero F] [IsAlgClosed F] [Nonempty X] [Fintype J] [Fintype D] in
theorem On.turn (hw : On g α r H σ w) (i : Turn P q) :
    On g α r H σ (rotate hz hq Δ τ w i) :=
  fun j => (rotate_norm hz hq Δ τ w i j).trans (hw j)

omit [Nonempty X] [Fintype J] [Fintype D] in
theorem On.marks (hw : On g α r H σ w) (d : D) (k) :
    ‖mark (w ∘ some) d k‖ = exp (-(n:ℝ) * pen (P.weight d * exp (-2*α)) n k.val) := by
  rw [mark]
  split
  · rename_i hk; simp [hk]
  exact hw _

omit [Nonempty X] [Fintype J] [Fintype D] in
theorem On.ordinary (hw : On g α r H σ w) (d : D) (hd : d ∉ Δ) (t) :
    ‖sig (w ∘ some) d t‖ = exp (α + P.radius σ d t) := by
  simpa [sig,surface,rays,hd] using hw (some (.inl ⟨d,t⟩))

omit [Fintype J] [Nonempty X] [Fintype D] [NumberField K] [Finite X] in
theorem charge_pos (P : Mux K A J D N) (Δ : Finset D) (α : ℝ) (d : Δ) :
    0 < charge P Δ α d := mul_pos (P.weight_pos _) (exp_pos _)

omit [Nonempty X] [Fintype J] [Fintype D] in
theorem On.rim (hw : On g α r H σ w) (hr : 0 < r) (hr' : r < 1) :
    g.Rim r (charge P Δ α) (pins Δ w) := by
  refine ⟨hr,hr',charge_pos _ _ _,fun j => ?_⟩
  simpa [pins,edgeVar,surface,rays,j.1.property,radii,
    exp_log (g.radius_pos r _ hr (charge_pos P Δ α) _)] using hw (edgeVar P n j)


variable [IsGalois ℚ K]
omit [Nonempty X] [Fintype J] [Fintype D] in
theorem tested (a : data g v α r ε M H q)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1)
    (hw : On g α r H (τ.comp e) w) (x : P.Assign n) (z) :
    Jacobi.test (center (charge P Δ α)
      ((ofData a).input e (mirror (InfinitePlace.mk (τ.comp e))) τ w x))
      (weight (charge P Δ α) ((ofData a).twist τ w)) z ≤
      g.price (pins Δ w) (srcs e τ Δ x) + ε := by
  have hstar : duals e (mirror (InfinitePlace.mk (τ.comp e))) τ Δ x = star (srcs e τ Δ x) :=
    _root_.funext fun i => mate_at P e τ _ _ _
  simp only [input,twist,hstar,matrix,put_comp]
  exact a.test _ (hw.rim hr hr') _ (fits e τ hf x) (w none) (hw none).le z

#print axioms tested
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
