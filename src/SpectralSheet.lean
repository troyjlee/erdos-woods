import SpectralMass
import SelectedTapped
import OrdersSheetWeight

/-!
# The integral sheet for an arbitrary common trace

Use the same integral flag at every cell over a fixed finite place.
At label τ the jet embedding uses τ⁻¹, so the marked pair is
acted on by τ. This inverts the local evaluation automorphism. A
common factor u in the flag weights allows for sampling in a panel.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Discount
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  {s : Size} (A : Layout s) (t : A.Piece → ℕ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u)

def sheetRows (a : A.Label) : Pairing (𝓞 E) := (A.mark a).elim 1 r.packetRows

theorem sheetRows_det (a : A.Label) : (r.sheetRows A a).det ≠ 0 := by
  unfold sheetRows
  cases A.mark a with
  | none => exact (Matrix.det_one (n:=Fin 2) (R:=𝓞 E)) ▸ one_ne_zero
  | some x => exact r.packet_det x

def sheet (t : A.Piece → ℕ) (n : ℕ) (hu : 0 ≤ u) : Sheet E A.Label where
  col := Prod.fst
  band a := a.2.val
  apart := A.apart
  main := A.main
  offset := A.offset t n
  mark g a := Relative.constants (r.sheetRows A a) g.symm
  ne g a := by
    rw [Relative.constants,← RingHom.map_det,scaled,Matrix.det_smul]
    apply RingOfIntegers.coe_ne_zero_iff.mp
    change g (((discr E:𝓞 E)^Fintype.card (Fin 2) * (r.sheetRows A a).det:𝓞 E):E) ≠ 0
    apply (map_ne_zero_iff _ g.injective).mpr
    apply RingOfIntegers.coe_ne_zero_iff.mpr
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (discr_ne_zero E))) (r.sheetRows_det A a)
  basis v := (r.integralFrame v).direct
  det v := FlagBasis.det_direct _
  shift v := u * flagRate q v.resPrime.val / 2
  pos v := div_nonneg (mul_nonneg hu (flagRate_nonneg _ v.resPrime.property)) (by norm_num)

theorem sheet_mass : (r.sheet A t n hu).mass (r.sheet A t n hu).main = totalMass s := A.mass

theorem frame_line (v : FinPlace E) (hw : 0 < rate q v.resPrime.val) (x : Fin 2 → E) :
    aligned x (fun j => ((r.integralFrame v).direct 0 j:E)) ↔
      aligned x (flag r.z (r.nearest v)) := by
  have he : (fun j => ((r.integralFrame v).direct 0 j:E)) = (r.archFrame v).direct 0 := by
    rw [← r.integralFrame_arch v,FlagBasis.map_direct]
    rfl
  have ha : aligned (flag r.z (r.nearest v)) ((r.archFrame v).direct 0) := by
    simp only [aligned,flag,row,one_mul,FlagBasis.direct,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    exact (mul_comm _ _).trans ((r.archFrame_fits v hw).symm.trans (mul_comm _ _))
  have hn : (r.archFrame v).direct 0 ≠ 0 := by
    intro h
    have e := (r.archFrame v).det_direct
    rw [Matrix.det_fin_two,h,Pi.zero_apply,Pi.zero_apply,zero_mul,zero_mul,sub_zero] at e
    exact zero_ne_one e
  obtain ⟨a,ha',eq⟩ := aligned_scalar (r.nonzero _ 1 (Or.inr one_ne_zero)) hn ha
  rw [he,eq,aligned,aligned,mul_left_comm,mul_left_comm (x 1) a]
  exact mul_right_inj' ha'

theorem sheet_realizes (B : Finset ℕ) :
    (r.sheet A t n hu).Realizes r (r.selectedFlags B) u := by
  refine ⟨fun _ _ => rfl,fun v _ hw x => ?_⟩
  have hp := rate_pos (q:=q) (p:=v.resPrime.val) hw
  rw [r.selectedFlags_root B v hp]
  exact r.frame_line v hp x

#print axioms sheet_realizes
end ErdosWoods.Comparison.Orders.Radicals
