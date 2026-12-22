import SpectralPrimed
import OrdersSweepCold

/-!
# The literal taps of a matrix bill organized by history
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {I : Sector} {R : Type} [Fintype R]
  {α m : Type} [Fintype α] [Fintype m]
  {U : Type} [Fintype U] [Nonempty U] {E : Env U}
  {xa : α → m → R → U → 𝓞 K} {V₀ : Reading L.series E}
  {d : α → ℝ} {h : R → ℝ} {H t : ℝ} {Y₀ : Test K E}
  (hx : ∀ a k i, E.Typed I (xa a k i))


open Sweep.Bands
variable {Λ : Type} [Fintype Λ] {z : m → U → Λ → 𝓞 K}
    (hz : ∀ k i, E.Typed I (fun x => z k x i)) (N : Matrix (α × R) Λ (𝓞 K))

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem matrix_posts (he : ∀ a k i, form N (z k) (a,i) = xa a k i) :
    matrixBill N z hz (fun o => d o.1 + h o.2) = posts hx d h := by
  rw [matrixBill,posts,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  simp only [he]

#print axioms matrix_posts

end ErdosWoods.Comparison.Orders.Tree.Polar
