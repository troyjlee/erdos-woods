import SelectedCascadeAnalytic
/-! Sparse tables admit approximating polynomials at every internal and final page. -/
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

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

open Approx
variable {R : Type} [CommRing R] {c : R →+* ℂ} (hc : Dense c)
  {Ω : (Point D N → ℂ) → Prop}

include hc

theorem polynomial (i j) : ByPoly c Ω (fun v => g.line v i j) := by
  cases i using tip_cases with
  | ht d =>
    simp only [line,move_tip]
    exact Approx.zero
  | hs e =>
    by_cases h : dst e = j
    · simp only [line,move_src,h,↓reduceIte,leg,←Complex.ofReal_inv]
      exact (const hc (g.factor e)⁻¹).mul (var _)
    simp only [line,move_src,h,↓reduceIte]
    exact Approx.zero

theorem partial_polynomial (t : ℝ) (i j) :
    ByPoly c Ω (fun v => Aged.upto B.age (g.line v) t i j) := by
  by_cases h : B.age i ≤ t
  · simp only [Aged.upto,cut,of_apply,h,↓reduceIte]
    exact g.polynomial hc _ _
  simp only [Aged.upto,cut,of_apply,h,↓reduceIte]
  exact Approx.zero

structure Converges (g : Sheet B N) (c : R →+* ℂ) (Ω : (Point D N → ℂ) → Prop)
    (p : ℕ → Kit D N (MvPolynomial (Point D N) R)) : Prop where
  up : ∀ i j, Limit c Ω (fun n => (p n).up i j) (fun v => (g.unitKit v).up i j)
  low : ∀ i j, Limit c Ω (fun n => (p n).low i j) (fun v => (g.unitKit v).low i j)
  fore : ∀ i j, Limit c Ω (fun n => (p n).fore i j) (fun v => (g.unitKit v).fore i j)
  back : ∀ i j, Limit c Ω (fun n => (p n).back i j) (fun v => (g.unitKit v).back i j)
  turn : ∀ i j, Limit c Ω (fun n => (p n).turn i j) (fun v => (g.unitKit v).turn i j)
  first : ∀ d e, Limit c Ω (fun n => (p n).first d e) (fun v => (g.unitKit v).first d e)
  scale : ∀ k, Limit c Ω (fun n => (p n).scale k) (fun v => (g.unitKit v).scale k)
  front : ∀ d, Limit c Ω (fun n => (p n).front d) (fun v => (g.unitKit v).front d)
  echo : ∀ t i j, Limit c Ω (fun n => (p n).echo t i j) (fun v => (g.unitKit v).echo t i j)
  all : ∀ i j, Limit c Ω (fun n => (p n).all i j) (fun v => (g.unitKit v).all i j)

omit [Fintype D] in
theorem base_old (x : ℂ) (h : star x = x) :
    ∃ a, Limit c Ω a (fun _ => x) ∧ ∀ n, a n ≠ 0 → x ≠ 0 :=
  (real hc h).supported _ fun _ _ => id

theorem tables (hne : ∃ v, Ω v) {r : ℝ} (h : ∀ v, Ω v → Damping (g.line v) r) :
    ∃ p : ℕ → Kit D N (MvPolynomial (Point D N) R),
      g.Converges c Ω p ∧ ∀ n, (p n).Sparse B := by
  have base (M : Matrix (Point D N) (Point D N) ℂ) (h : ∀ i j, star (M i j) = M i j) :=
    fun i j => base_old hc (Ω:=Ω) (M i j) (h i j)
  let k := g.unitKit 0
  choose up hu hup using base k.up (fun i j => by simp [k,unitKit,matC_apply])
  choose low hl hlp using base k.low (fun i j => by simp [k,unitKit,matC_apply])
  choose back hb hbp using base k.back (fun i j => by
    simp [k,unitKit,Setup.backward_real,matC_apply])
  choose turn ht htp using base k.turn (fun i j => by
    simp only [k,unitKit,Setup.gate,matC_apply]
    simp)
  choose fore hf hfp using base k.fore (fun i j => by
    simp only [k,unitKit,Setup.backward_real,Setup.gate,← map_mul,matC_apply]
    simp)
  choose first hh hhp using fun i j => base_old hc (Ω:=Ω) (k.first i j)
    (by simp [k,unitKit,matC_apply])
  choose scale hs using fun e => const hc (Ω:=Ω) (g.factor e)⁻¹
  choose front hr using fun d => const hc (Ω:=Ω) (g.lead d)⁻¹
  choose list ha using response hc g.A.gate (g.polynomial hc) h
  choose echo he hep using fun t i j =>
    (response hc g.A.gate (g.partial_polynomial hc t)
      (fun v hv => cut_damp (h v hv) (fun i => B.age i ≤ t)) i j).supported
      (B.tag i = B.tag j) (fun v hv => (g.sparse v (h v hv)).echo t i j)
  let p (n : ℕ) : Kit D N (MvPolynomial (Point D N) R) := {
    up := of fun i j => up i j n
    low := of fun i j => low i j n
    back := of fun i j => back i j n
    turn := of fun i j => turn i j n
    fore := of fun i j => fore i j n
    first := of fun i j => first i j n
    scale := fun e => scale e n
    front := fun d => front d n
    echo := fun t => of fun i j => echo t i j n
    all := of fun i j => list i j n }
  refine ⟨p,⟨hu,hl,hf,hb,ht,hh,?_,?_,he,ha⟩,?_⟩
  · intro e n v x hx hn hv
    simpa only [p,unitKit,Complex.ofReal_inv] using hs e hx hn hv
  · intro d n v x hx hn hv
    simpa only [p,unitKit,Complex.ofReal_inv] using hr d hx hn hv
  obtain ⟨v,hv⟩ := hne
  have hx := g.sparse v (h v hv)
  intro n
  exact {
    up := fun i j h => hx.up i j (hup i j n h)
    low := fun i j h => hx.low i j (hlp i j n h)
    back := fun i j h => hx.back i j (hbp i j n h)
    fore := fun i j h => hx.fore i j (hfp i j n h)
    turn := fun i j h => hx.turn i j (htp i j n h)
    first := fun d e h => hx.first d e (hhp d e n h)
    echo := fun t i j h => hep t i j n h }

#print axioms tables
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
