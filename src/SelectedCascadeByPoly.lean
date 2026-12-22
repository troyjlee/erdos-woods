import SelectedCascadeDecay
/-! Scalar approximation by polynomials in all edge variables simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]
open Filter Topology MvPolynomial
namespace Approx
variable {I R : Type} [CommRing R] {c : R →+* ℂ} {Ω : (I → ℂ) → Prop}

def Dense (c : R →+* ℂ) : Prop :=
  ∀ x : ℝ, ∃ a : ℕ → R, Tendsto (c ∘ a) atTop (𝓝 (x:ℂ))

def Limit (c : R →+* ℂ) (Ω : (I → ℂ) → Prop) (p : ℕ → MvPolynomial I R)
    (f : (I → ℂ) → ℂ) : Prop :=
  ∀ {n : ℕ → ℕ} {v : ℕ → I → ℂ} {x : I → ℂ}, Ω x → Tendsto n atTop atTop →
    Tendsto v atTop (𝓝 x) →
    Tendsto (fun i => eval₂Hom c (v i) (p (n i))) atTop (𝓝 (f x))

def ByPoly (c : R →+* ℂ) (Ω : (I → ℂ) → Prop) (f : (I → ℂ) → ℂ) :=
  ∃ p, Limit c Ω p f

variable {f g : (I → ℂ) → ℂ}

theorem Limit.zero : Limit c Ω 0 (fun _ => 0) := by
  intro n v x hx hn hv
  simp

theorem zero : ByPoly c Ω (fun _ => 0) := ⟨_,Limit.zero⟩

theorem const (h : Dense c) (a : ℝ) : ByPoly c Ω (fun _ => (a:ℂ)) := by
  obtain ⟨u,hu⟩ := h a
  refine ⟨fun n => C (u n), ?_⟩
  intro n v x hx hn hv
  simpa only [eval₂Hom_C,Function.comp_def] using hu.comp hn

theorem var (i : I) : ByPoly c Ω (fun x => x i) := by
  refine ⟨fun _ => X i, ?_⟩
  intro n v x hx hn hv
  simpa only [eval₂Hom_X'] using tendsto_pi_nhds.mp hv i

namespace ByPoly
theorem neg (hf : ByPoly c Ω f) : ByPoly c Ω (fun x => -f x) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨-p,?_⟩
  intro n v x hx hn hv
  simpa only [Pi.neg_apply,map_neg] using (hp hx hn hv).neg

theorem mul (hf : ByPoly c Ω f) (hg : ByPoly c Ω g) :
    ByPoly c Ω (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p*q,?_⟩
  intro n v x hx hn hv
  simpa only [Pi.mul_apply,map_mul] using (hp hx hn hv).mul (hq hx hn hv)

theorem sum {J : Type} [Fintype J] {a : (I → ℂ) → J → ℂ}
    (h : ∀ j, ByPoly c Ω (fun x => a x j)) :
    ByPoly c Ω (fun x => ∑ j, a x j) := by
  choose p hp using h
  refine ⟨fun m => ∑ j, p j m,?_⟩
  intro n v x hx hn hv
  simp only [map_sum]
  exact tendsto_finsetSum _ (fun j _ => hp j hx hn hv)

theorem supported (hf : ByPoly c Ω f) (P : Prop) (hz : ∀ x, Ω x → f x ≠ 0 → P) :
    ∃ p : ℕ → MvPolynomial I R, Limit c Ω p f ∧ ∀ n, p n ≠ 0 → P := by
  obtain ⟨p,hp⟩ := hf
  by_cases h : P
  · exact ⟨p,hp,fun _ _ => h⟩
  refine ⟨0,?_,by simp⟩
  intro n v x hx hn hv
  rw [show f x = 0 from by_contradiction fun he => h (hz x hx he)]
  exact Limit.zero hx hn hv

end ByPoly

#print axioms ByPoly.sum
end Approx
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
