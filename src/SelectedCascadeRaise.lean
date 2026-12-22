import SelectedCascadeBoundedTest
/-! Archimedean payment for the individual joint coefficient. -/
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


def idleCost (Δ : Finset D) (α : ℝ) (x : P.Assign n) :=
  ∑ d ∈ Δᶜ, (n:ℝ)*(P.weight d * exp (-2*α))/2 * ‖idle e τ w d x‖^2

def charge (P : Mux K A J D N) (Δ : Finset D) (α : ℝ) (d : Δ) :=
  P.weight d * exp (-2*α)

def cells (P : Mux K A J D N) (n : ℕ) := (Nat.card (P.Assign n):ℝ)

omit [NumberField K] in
theorem width (P : Mux K A J D N) (n : ℕ) : 1 ≤ cells P n := by
  unfold cells
  exact_mod_cast Nat.card_pos (α:=P.Assign (n:ℝ))

omit [Finite X] [Nonempty X] [Fintype J] in
theorem split (h : ℕ) (x : P.Assign n) (k : Powers P n) :
    ‖A₀.joint e u τ w h x k‖ =
      ((∏ d : Δ, ‖mark (w ∘ some) d.val (k d)‖) *
        ‖entry h (fun i => τ ((i.factorial:F)⁻¹)) (A₀.input e u τ w x)
          (A₀.damp τ w) (counts Δ k)‖) *
      ∏ d ∈ Δᶜ, ‖mark (w ∘ some) d (k d)‖ * ‖idle e τ w d x‖ ^ (k d).val := by
  simp only [joint,norm_mul,norm_prod,norm_pow,prod_mul_distrib]
  rw [←prod_compl_mul_prod Δ (fun d => ‖mark (w ∘ some) d (k d)‖),
    prod_coe_sort Δ (fun d => ‖mark (w ∘ some) d (k d)‖)]
  ring

theorem bound {h : ℕ} {r : Port P n → ℝ}
    (hn : 1 ≤ (n:ℝ)) (he : A₀.Enclosed e u r (charge P Δ α) h)
    (hw : ∀ i, ‖w i‖ = r i)
    (hv : ∀ d k, ‖mark (w ∘ some) d k‖ =
      exp (-(n:ℝ) * pen (P.weight d * exp (-2*α)) n k.val))
    (k : Powers P n) (x : P.Assign n) {H : ℝ}
    (hp : ∀ z, Jacobi.test (center (charge P Δ α) (A₀.input e u τ w x))
        (weight (charge P Δ α) (A₀.twist τ w)) z ≤ H) :
    ‖A₀.joint e u τ w h x k‖ ≤ exp ((n:ℝ) * H / 2 +
      overhead Δ (cells P n) + idleCost e τ w Δ α x) := by
  obtain ⟨M,hM,hs⟩ := he k x τ w hw
  have hm (d : D) : 0 < P.weight d * exp (-2*α) :=
    mul_pos (P.weight_pos _) (exp_pos _)
  have hl (i : Δ) : (counts Δ k i:ℝ) ≤ cells P n :=
    Nat.cast_le.mpr (k i).isLt.le
  have hd : A₀.damp τ w = taper n (A₀.twist τ w) := by
    ext d j; simp [damp,taper,map_ofNat,div_eq_mul_inv]

  rw [split,exp_add]
  simp_rw [hv]
  refine mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le
  · rw [mul_comm,hd,show (fun i : ℕ => τ ((i.factorial:F)⁻¹)) =
        recFac from _root_.funext fun i => by simp [recFac]]
    exact compensated hn (fun i : Δ => hm i) (width P n) hl hM hs hp
  rw [idleCost,exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun d _ =>
    PowerPrice.pow_le (hm d) (zero_lt_one.trans_le hn) (k d) (norm_nonneg _))

#print axioms bound
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
