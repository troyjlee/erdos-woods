import SelectedCascadeMappedBand
/-! On one page the entire block sees a single sample. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) {n : ℕ}

variable (i : J × Page B E n)


variable (σ : K →+* ℂ)

theorem clean_eq :
    (atlas B Q hk g n).scene σ i =
      fun x => (B i.1).arch σ (x i.2) := by
  funext x y
  let p : Σ i, Room B E n i := ⟨i,y⟩
  change σ (((gridAt B Q hk g n).carrier true (route p).1 (route p).2.castSucc x : 𝓞 K) : K) = _
  have hp : (gridAt B Q hk g n).page (route p).1 (route p).2 = i.2 := route_page p
  simp only [Mux.carrier,↓reduceIte,Fin.lastCases_castSucc,hp]
  rfl

variable [Finite X] [Nonempty X]

omit [NumberField K] in
theorem average {U : Type} [Finite U] (s : U) (f : X → ℝ) :
    letI := Fintype.ofFinite X
    letI := Fintype.ofFinite (U → X)
    (𝔼 x : U → X, f (x s)) = 𝔼 x, f x := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (U → X)
  let _ := Fintype.ofFinite ({u : U // u ≠ s} → X)
  let e : (U → X) ≃ X × ({u : U // u ≠ s} → X) := Equiv.piSplitAt s (fun _ => X)
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [←univ_product_univ,expect_product]
  simp

theorem average_node {U D : Type} [Finite U] [Fintype D] (s : U)
    {b : D → Band} (G : Gauge b) (z : X → D → ℂ) :
    G.node (fun x : U → X => z (x s)) = G.node z := by
  have h := average s (fun x => G.value (z x))
  simp only [Gauge.node,Gauge.moment]
  exact congrArg (fun a : ℝ => (a + _) / 2 + _ - _) h

theorem paid_eq :
    (program B Q hk g σ i).paid ((atlas B Q hk g n).scene σ i)
        ((atlas B Q hk g n).massL i) ((atlas B Q hk g n).massR i) =
      tariff B Q hk g i * ((B i.1).gauge σ).node ((B i.1).arch σ) := by
  rw [massL_eq,massR_eq,clean_eq,program,Gauge.thicken_paid,average_node]

#print axioms paid_eq
end Pack
end ErdosWoods.Comparison.Orders.Cascade
