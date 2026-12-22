import SelectedCascadePlain
import SelectedCascadeCompensated
/-! Simultaneous power coefficients combining the quadratic and ordinary channels. -/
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


abbrev Powers (P : Mux K A J D N) (n : ℕ) :=
  D → Fin (Nat.card (P.Assign n))

def damp : Matrix Δ Δ R :=
  Matrix.of fun d j => - A₀.twist f z d j * f ((2 * (n:F))⁻¹)

def counts (Δ : Finset D) (k : Powers P n) (i : Δ) : ℕ := (k i).val

variable [Fintype D] (h : ℕ) (x : P.Assign n) (k : Powers P n)

def joint : R :=
  (∏ d, mark (z ∘ some) d (k d)) *
    ((∏ d ∈ Δᶜ, (idle e f z d x) ^ (k d).val) *
      Hermite.entry h (fun i => f ((i.factorial:F)⁻¹))
        (A₀.input e u f z x) (A₀.damp f z) (counts Δ k))

theorem mapped (g : R →+* R') :
    g (A₀.joint e u f z h x k) = A₀.joint e u (g.comp f) (g ∘ z) h x k := by
  have h₁ : (A₀.damp f z).map g = A₀.damp (g.comp f) (g ∘ z) := by
    ext i j
    simp [damp,map_twist]
  have h₂ : g ∘ A₀.input e u f z x = A₀.input e u (g.comp f) (g ∘ z) x :=
    funext (map_input A₀ e u f z g x)
  simp only [joint,map_mul,map_prod,mark,apply_ite g,map_one,
    map_pow,map_idle,Hermite.map_entry,h₁,h₂]
  rfl

variable [Fintype J]


theorem plain (hfull : Full P Δ) (hz : z none = 1) (hh : Nat.card (P.Assign n) ≤ h)
    (h₀ : 0 < h) :
    A₀.joint e u f z h x k =
      ∏ d, mark (z ∘ some) d (k d) * original e f z Δ d x ^ (k d).val := by
  have hc (i : ℕ) : (i.factorial:R) * f ((i.factorial:F)⁻¹) = 1 := by
    rw [←map_natCast f,←map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'),map_one]
  have hd : A₀.damp f z = 0 := by
    ext i j
    simp [damp,twist,hz,Kit.hessian]
  rw [joint,hd,Hermite.entry_plain (k:=counts Δ k) h₀ (fun i => lt_of_lt_of_le (k i).isLt hh) _ hc,
    prod_mul_distrib]
  congr 1
  rw [← prod_compl_mul_prod Δ (fun d => original e f z Δ d x ^ (k d).val)]
  congr 1
  · exact prod_congr rfl fun i hi => congrArg (· ^ (k i).val)
      (inactive e f z (mem_compl.mp hi) x)
  rw [←prod_coe_sort Δ (fun d => original e f z Δ d x ^ (k d).val)]
  exact prod_congr rfl fun (i : Δ) _ => congrArg (· ^ (k i).val) (A₀.active e u f z hfull hz i x)

#print axioms plain
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
