module
public import OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
public import OAI.NumberTheory.Beal.WindowPrice.Candidate
public import OAI.NumberTheory.Beal.WindowPrice.Grid
import all OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
import all OAI.NumberTheory.Beal.WindowPrice.Candidate
import all OAI.NumberTheory.Beal.WindowPrice.Grid
/-! Dilation averaging with a joint sheet price. The packed-cost step follows
OpenAI's WindowPrice.ProtocolBounds, leaving the cost of a grid free. -/
public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Filter Topology
open WindowPrice.Pool
namespace Average

variable {K X D : Type} [Field K] {A : Env X} [Fintype D] [DecidableEq D]
  (P : Mux K A Unit D 1) (g : Factor) {n : ℕ}

theorem sheet_weight (i : D) (f : Mux.Fiber n i) (j : Fin (n+1)) :
    (P.factor g (Mux.line i (j,f))).val =
      (P.factor g (Mux.line i (0,f))).val * Sensor.ratio (P.base i) ^ j.val :=
  P.factor_line g i f j

theorem sheet_band (F : Σ i : D, Mux.Fiber n i) (j : Fin (n+1)) :
    (P.grid g n).band F j =
      (P.stretch (P.factor g (Mux.line F.1 (j,F.2)))).base F.1 :=
  P.band_grid g _ _

variable [Finite X] [Nonempty X] [NumberField K] {t : Test K A}
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  (v₀ : FinPlace K) (h : Z.WindowProtocol)
  (m : P.Match t) {κ : ℝ} [Profiles] (V : Finset (FinPlace K)) (hk : 0 < κ)
  {c : ℝ}

include h m in
theorem combined
    (hm : (∑ v ∈ V, v.place.weight * ((P.grid g n).cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0))) ≤
      (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) -
      (P.grid g n).cost (Z.coldLab v₀) 0 + c) :
    (∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s)) ≤ c := by
  have ha := hm.trans (add_le_add
    (sub_le_sub (discount_grid Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid _ _ _ h m,warm_grid _ _ h m] at ha
  rw [← sub_le_iff_le_add'] at ha
  refine le_trans (le_of_eq ?_) ha
  simp only [gap,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

include h m in
theorem settle (fees : ℕ → ℝ) (lim : Tendsto fees atTop (𝓝 c))
    (hm : ∀ n g,
      (∑ v ∈ V, v.place.weight * ((P.grid g n).cost (Z.coldLab v₀) 0 -
        Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0))) ≤
      (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) -
      (P.grid g n).cost (Z.coldLab v₀) 0 +
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * fees n) :
    (∑ v ∈ V, v.place.weight * ((frame Z v₀).C.cost t - ((frame Z v₀).W v κ).cost t)) ≤
      (frame Z v₀).C.cost (t.discount κ) - (frame Z v₀).C.cost t + c := by
  have ha : factorMean (gap Z v₀ t V hk) ≤ c := by
    refine ge_of_tendsto' lim fun n => ?_
    exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n))
      fun g => combined P g Z v₀ h m V hk (hm n g)
  rw [← sub_le_iff_le_add']
  unfold gap at ha
  simpa only [C_cost,W_cost _ _ _ _ hk,Mean.sub,Mean.sum,Mean.mul] using ha

#print axioms settle
end Average
end ErdosWoods.Comparison.Orders.Cascade
