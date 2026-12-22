import SelectedCascadeRaise
/-! Use one rotation on marked edges and independent signs on every ordinary variable. -/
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


abbrev Signs (P : Mux K A J D N) := Sigma P.Term → Bool
abbrev Turn (P : Mux K A J D N) (q : ℕ) := Fin q × Signs P

variable {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (Δ : Finset D) (τ : F →+* ℂ) (w : Port P n → ℂ)

def spin (P : Mux K A J D N) {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q)
    (hq : 0 < q) (Δ : Finset D) (n : ℕ) (a : Turn P q) :
    Twist F (Var (P.Assign n) P.Term) where
  mul
    | .inl t => if t.1 ∈ Δ then ζ^a.1.val else if a.2 t then -1 else 1
    | .inr _ => 1
  unit i := by
    cases i with
    | inr => exact ⟨1,one_pos,one_pow _⟩
    | inl t =>
      change ∃ r : ℕ, 0 < r ∧
        (if t.1 ∈ Δ then ζ^a.1.val else if a.2 t then -1 else 1) ^ r = 1
      split
      · exact ⟨q,hq,by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]⟩
      · exact ⟨2,by decide,by split <;> simp⟩

def rotate (i : Turn P q) := (spin P hz hq Δ n i).lift.rotate τ w

omit [NumberField K] [IsAlgClosed F] [CharZero F] in
theorem rotate_norm (a : Turn P q) (j) :
    ‖rotate hz hq Δ τ w a j‖ = ‖w j‖ := by
  rw [rotate,Twist.rotate,norm_mul,Twist.norm_eq,one_mul]

omit [NumberField K] [IsAlgClosed F] [CharZero F] in
theorem spin_pins (a : Turn P q) :
    pins Δ (rotate hz hq Δ τ w a) = τ ζ ^ a.1.val • pins Δ w := by
  funext i
  simp [pins,rotate,spin,edgeVar,Twist.rotate,Twist.lift,Option.elim,i.1.property]

variable [Fintype D] [Fintype J] [Finite X]
omit [NumberField K] [Fintype D] [Finite X] [Fintype J] in
theorem sign_mean [Fintype (Signs P)] (i : Fin q) (d : D) (hd : d ∉ Δ)
    (x : P.Assign n) :
    (𝔼 η : Signs P, ‖idle e τ (rotate hz hq Δ τ w (i,η)) d x‖^2) =
    ∑ t, ‖sig (w ∘ some) d t * τ (P.coefficient e true n d t x)‖^2 := by
  let a (t : P.Term d) : Sigma P.Term := ⟨d,t⟩
  have h' : Function.Injective a := fun _ _ he => by simpa [a] using he
  rw [← signs a h']
  apply expect_congr rfl
  intro η _
  simp [idle,sig,rotate,spin,Twist.rotate,Twist.lift,Option.elim,hd,apply_ite τ,ite_mul,a]

#print axioms sign_mean
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
