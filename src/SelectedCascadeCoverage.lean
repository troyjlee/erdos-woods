import SelectedCascadeTax
/-! The initial inner request also covers arrivals from above the first page. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix




open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ} {T : ℝ}
  {Δ : Finset D} {W F : ℝ}

variable [Fintype D] {U : ℝ}


namespace Tips

def Head (g : Tips P) (S : P.Schedule v κ) (W F T : ℝ) (d : D) :=
  ∀ r ≥ g.a d,
    let f := flow S W F T d
    (P.start d + 1)*(S.h*T) - F + (f.edge 0 - f.rank 0)/r ≤ f.curve.full r

variable (g : Tips P) (S : P.Schedule v κ) (W F : ℝ)

theorem head (d : D) : ∀ᶠ T in atTop, g.Head S W F T d := by
  let z := { corePath S d with off := P.start d + 1, large := (P.start_gt d).le.trans (le_add_of_nonneg_right one_pos.le) }
  filter_upwards [Tilt.head z (S.γ d) (weight P W d) F (a:=g.a d) (g.above d)] with T h
  intro r hr
  dsimp only
  rw [Flight.edge_zero]
  have h' := (h r hr).le
  unfold Flight.line at h'
  simp only [Tilt.path, Fin.val_zero, Nat.cast_zero, sub_zero] at h'
  exact h'

end Tips
namespace Plot

variable (C : Plot S T Δ)

theorem deep (e : Δ) (g : Tips P) (he : C.tax e = g.tax S T e)
    (ht : g.Head S C.W C.F T e) (r : ℝ) (hr : 0 < r) :
    C.bell (P.start e) r ≤ (C.lead e).finalReq r + (C.tax e - C.W)/r := by
  let f := flow S C.W C.F T e
  have h₀ : 0 ≤ C.tax e - C.W := by linarith [C.large e,C.reserve,C.hw]
  have hv := div_nonneg h₀ hr.le
  have hu : f.rank 0 ≤ C.U := C.net.rank e 0
  apply max_le
  · exact add_nonneg (le_max_of_le_right (le_max_left ..)) hv
  by_cases h : r ≤ g.a e
  · suffices C.edgeLevel (P.start e) - C.U/r ≤
        (f.level 0 - (f.rank 0 - C.W)/r) + (C.tax e-C.W)/r from
      this.trans (add_le_add (le_max_of_le_left
        (le_max_of_le_left (le_max_right ..))) le_rfl)
    have hle := mul_le_mul_of_nonneg_right h (mul_pos S.pos C.net.pos).le
    have hz : f.level 0 = P.start e * (S.h*T) - C.F := by simp [f,level,step]
    rw [edgeLevel,hz,he,Tips.tax]
    field_simp
    linarith
  · suffices C.edgeLevel (P.start e) - C.U/r ≤
        (f.curve.full r - (f.edge 0 - C.W)/r) + (C.tax e-C.W)/r from
      this.trans (add_le_add (le_max_of_le_right (le_max_right ..)) le_rfl)
    have hle : C.edgeLevel (P.start e) + (f.edge 0 - f.rank 0)/r ≤ f.curve.full r :=
      ht r (le_of_not_ge h)
    field_simp at hle ⊢
    linarith [C.hw]

end Plot

#print axioms Plot.deep
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
