import SpectralPanelRoute
import SpectralStable
import SpectralOutside

/-!
# Separate the stable panel from all places of the auxiliary prime bands
-/

set_option autoImplicit false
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

variable {u : ℝ} (hu : 0 ≤ u)
open Cone WindowPrice

variable {J X : Type} [Fintype J] [Finite X] [Nonempty X]
  {A₀ : Env X} {κ δ : ℝ}
variable (M : Machine E A₀ J P.Packets P.Dimensions) (hk : 0 < κ)

omit [IsGalois ℚ E] in
theorem away_sheet (hy : 0 < y) (hn : v.resPrime.val ∉ ErdosWoods.Comparison.Four.Spectral.support y) :
    (r.sheet F (V.trace F) (2*m) hu).basis v = 1 ∧
    (r.sheet F (V.trace F) (2*m) hu).shift v = 0 := by
  have hz : rate (Row.ratio y j) v.resPrime.val = 0 := by
    rw [rate,Nat.factorization_eq_zero_of_not_dvd
      (units_outside hy v.resPrime.property hn j).2.2,effWeight_zero]
  constructor
  · change (r.integralFrame v).direct = 1
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [integralFrame,frameAt,hz,FlagBasis.map,FlagBasis.identity,FlagBasis.direct]
  · simp [sheet,flagRate,hz]

theorem away_panel (hy : 0 < y) (hn : v.resPrime.val ∉ ErdosWoods.Comparison.Four.Spectral.support y)
    (i : Index P.plan.process.grade) :
    (P.sheets hu i).basis v = 1 ∧ (P.sheets hu i).shift v = 0 := by
  change Option P.plan.Out at i
  cases i with
  | none => exact away_sheet (r:=r) (V:=V) (F:=F) v hu hy hn
  | some _ => exact ⟨rfl,rfl⟩

def panel (hy : Row.Ready y s.cut) (hm : 0 < m) (hscale : 1 ≤ u)
    (sub : relevant s y ⊆ S) (pr : ∀ p ∈ S, Nat.Prime p)
    (remote : Finset (FinPlace E)) (hs : Disjoint (points E S) remote)
    (hd : 0 < δ) (hn : ∀ a i, 0 ≤ M.d a + M.t i)
    (hu' : ∀ i, M.t i + δ ≤ M.U) (gap : ∀ j, ∀ i < j, M.t j + δ ≤ M.t i)
    {b' : P.plan.In → ℝ} (Z : P.Rigged b')
    (h : ∀ x : Board E F, M.Served Z.Y hk x.1⁻¹ x.2.val (P.loadAt x)) :=
  M.bench (J:=fun _ => F.Label) r (P.sheets hu) hk hd (P.panel_routed hu M hk Z h hu' gap)
    hn hs (P.sheets_active hu hm _ (r.row_sheet F (V.trace F) (2*m) hu hy hscale sub pr))
    (fun v hv => P.away_panel v hu hy.positive fun hm => disjoint_left.mp hs
      (mem_points.mpr (sub (support_sub s y hm))) hv)

#print axioms panel

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
