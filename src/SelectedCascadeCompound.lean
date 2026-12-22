import SelectedCascadeCleared
/-! Stability of the observation algebra under the Hermite prescription. -/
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


theorem composed {I Y : Type} [Fintype I] {U : Subring (Y → R)}
    {c : ℕ → R} {y : Y → I → R} {Z : Matrix I I R}
    (hc : ∀ i, (fun _ => c i) ∈ U)
    (hy : ∀ i, (fun x => y x i) ∈ U)
    (hz : ∀ i j, (fun _ => Z i j) ∈ U) (h : ℕ) (k : I → ℕ) :
    (fun x => Hermite.entry h c (y x) Z k) ∈ U := by
  let C' (i : ℕ) : U := ⟨_,hc i⟩
  let y' (i : I) : U := ⟨_,hy i⟩
  let Z' : Matrix I I U := Matrix.of fun i j => ⟨_,hz i j⟩
  let a : U := Hermite.entry h C' y' Z' k
  have ha : a.val = fun x => Hermite.entry h c (y x) Z k := by
    funext x
    exact Hermite.map_entry ((Pi.evalRingHom (fun _ : Y => R) x).comp U.subtype) _ _ _ _ _
  exact ha ▸ a.property

theorem closed [Fintype D] {U : Subring (P.Assign n → R)}
    (hm : ∀ d k, (fun _ => mark (z ∘ some) d k) ∈ U)
    (hc : ∀ a, (fun _ => f a) ∈ U)
    (hy : ∀ d, (fun x => A₀.input e u f z x d) ∈ U)
    (ht : ∀ d j, (fun _ => A₀.twist f z d j) ∈ U)
    (hi : ∀ d, d ∉ Δ → idle e f z d ∈ U)
    (h : ℕ) (k : Powers P n) : (fun x => A₀.joint e u f z h x k) ∈ U := by
  have hh : (∏ d, (fun _ : P.Assign n => mark (z ∘ some) d (k d))) ∈ U :=
    U.prod_mem (fun _ _ => hm ..)
  have ho : (∏ d ∈ Δᶜ, idle e f z d ^ (k d).val) ∈ U :=
    U.prod_mem (fun d hd => pow_mem (hi d (mem_compl.mp hd)) _)
  have hr := composed (U:=U) (c:=fun i => f ((i.factorial:F)⁻¹))
    (Z:=A₀.damp f z) (y:=A₀.input e u f z) (fun _ => hc _) hy
    (fun d j => U.mul_mem (U.neg_mem (ht d j)) (hc _)) h (counts Δ k)
  convert U.mul_mem hh (U.mul_mem ho hr) using 1
  funext x
  simp only [Pi.mul_apply,prod_apply,Pi.pow_apply,joint]

#print axioms closed
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
