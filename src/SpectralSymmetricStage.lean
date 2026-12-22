import SpectralTariff
import SpectralScalarStage

/-!
# The symmetric stage at a sampled band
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

open ErdosWoods.Comparison.Orders.Symmetric (History)
open Haar (sample sampleShift)
variable (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (Ω : Band)

structure Sampled (s : Size) where
  x : ℝ
  hist : ∃ M f, History D.Q (r.tappedAt v D (sampleShift (Row.ratio y j) v.resPrime Ω) s)
    (r.requests v s (sample Ω)) M x f
  lower : r.packetFloor v D s (sample Ω) ≤ x

theorem sampled (hy : Row.Ready y s.cut)
    (hΩ : (sample Ω:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) : Nonempty (r.Sampled v D Ω s) := by
  obtain ⟨M,x,g,hg,hx⟩ := r.absolute_exists v D
    (sampleShift (Row.ratio y j) v.resPrime Ω) hy hΩ
  exact ⟨x,⟨M,g,hg⟩,hx⟩

namespace Sampled
variable {r v D Ω} (L : r.Sampled v D Ω s) (b : Jet.Initial D.Q)

def symmetric : Jet.Stage D.Q where
  main := r.requests v s (sample Ω)
  offset := enumerate v A (r.offsets A t n) (sample Ω)
  matrix := r.plainAt v D s (sample Ω)
  det := r.plainAt_det v D s (sample Ω)
  flag := (r.integralFrame v).direct
  inv := D.Q.of.mapMatrix (r.integralFrame v).inverse
  left := r.frame_right v D.Q
  right := r.frame_left v D.Q
  phase := b.phase
  base := b.base
  base_teich := b.teich
  base_ne := b.ne
  z := diagAt v (q:=Row.ratio y j) D.Q Ω
  teich := bracket_teich _ _
  nz := (sampleShift (Row.ratio y j) v.resPrime Ω).nonzero D.Q b.phase
  x := L.x
  hist := L.hist

theorem tap {u : ℝ} (h : (sample Ω:ℝ)/Ω.lo ≤ u) (k : Rows n) :
    let H := L.symmetric A t n b
    D.Q.w H.phase (H.base * Jet.monomial H.z k) ≤
      b.price + Ω.lo * taps (Row.ratio y j) v.resPrime u k := by
  intro H
  rw [H.tap_add]
  exact add_le_add le_rfl (tap_bound v D.Q b.phase h k)

theorem charge (ht : A.Enough t) (hn : Even n) (ho : 1 ≤ (sample Ω:ℝ)) :
    let H := L.symmetric A t n b
    r.panelValue v A D t n (sample Ω) ≤ Jet.expense D.Q H.turned H.main H.offset H.x n :=
  r.panel_le v A D t n ht hn ho (sampleShift _ _ Ω) L.lower

#print axioms tap
#print axioms charge
end Sampled
end ErdosWoods.Comparison.Orders.Radicals
