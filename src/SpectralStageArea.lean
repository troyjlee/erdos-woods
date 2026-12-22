import SpectralSession

/-!
# Lengths and prices of the two kinds of local stages
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

theorem main_area {x : ℝ} (hx : 1 ≤ x) (h : F.Enough (V.trace F)) :
    Jet.volumeWeight (r.requests v s x) (enumerate v F (r.offsets F (V.trace F) (2*m)) x)
      (2*m) =
      Symmetric.rank (2*m) * (↑(2*m:ℕ) * (traces v F (V.trace F) x).length) := by
  unfold Jet.volumeWeight
  congr 1
  simpa only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one] using
    r.mean_sum v F (V.trace F) (2*m) h (even_two_mul m) hx (fun _ => 1)

theorem main_size (x : ℝ) :
    ((enumerate v F (Function.curry (P.blockOrders (Index.main _))) x).length:ℝ) =
      Symmetric.rank (2*m) * (↑(2*m:ℕ) * (traces v F (V.trace F) x).length) := by
  have h (g) (I) : (P.blockOrders (Index.main P.plan.process.grade) (g,I):ℝ) =
      ((2*m:ℕ):ℝ) * Symmetric.rank (2*m) * (V.trace F I:ℝ) := by
    rw [blockOrders,Nat.cast_sum]
    exact V.main_sum_eq r F (g,I)
  rw [enumerate_length,traces,enumerate_length]
  simp only [Function.curry,h,mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun I _ => sum_congr rfl fun _ _ => ?_
  ring

theorem scalar_orders (l : P.plan.Out) : P.blockOrders (Index.scalar _ l) = P.residual l := by
  funext x
  let : Unique (Rows (P.Dimensions (Index.scalar P.plan.process.grade l))) :=
    inferInstanceAs (Unique (Fin 1))
  rw [blockOrders,Fintype.sum_unique]
  rfl

omit [IsGalois ℚ E] in
theorem unscaled (G : Jet.Stage D.Q) (n : ℕ) :
    G.cost n 1 =
      Jet.expense D.Q G.turned G.main G.offset G.x n + G.mass n * D.Q.w G.phase G.base := by
  simp [Jet.Stage.cost,Jet.prefixLoss,D.Q.w_one,List.map_const']

def bias (v : FinPlace E) (i : Index P.plan.process.grade) :=
  (P.Dimensions i:ℝ) * (P.sheets zero_le_one i).shift v

def startPrice (v : FinPlace E) (Ω : Band) (t₀ : Index P.plan.process.grade → ℝ)
    (u : ℝ) (i : Index P.plan.process.grade) :=
  (sample Ω:ℝ) * (t₀ i / u - P.bias v i)

def Starts (L : Index P.plan.process.grade → Jet.Initial D.Q)
    (Ω : Band) (t₀ : Index P.plan.process.grade → ℝ) (u : ℝ) : Prop :=
  ∀ i, P.startPrice v Ω t₀ u i - (sample Ω:ℝ) * (u-1) ≤ (L i).price ∧
    (L i).price ≤ P.startPrice v Ω t₀ u i

theorem bias_main : P.bias v (Index.main _) =
    ((2*m:ℕ):ℝ) * (flagRate (Row.ratio y j) v.resPrime.val / 2) := by
  change ((2*m:ℕ):ℝ) * (1 * flagRate (Row.ratio y j) v.resPrime.val / 2) = _
  rw [one_mul]

theorem bias_scalar (l : P.plan.Out) : P.bias v (Index.scalar _ l) = 0 :=
  mul_zero _

#print axioms main_area
#print axioms main_size
#print axioms unscaled


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
