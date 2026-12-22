import SpectralFiniteHeight
import SelectedPacketMetric

/-!
# Evaluating the archimedean height at the actual lifted mark
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (J rank pivotSq)

theorem image_eq (x : Board E F) :
    r.image (r.cls F x) =
      (algebraMap (𝓞 E) E).mapMatrix
        (Relative.constants (r.sheetRows F (r.cellLabel F x.1 x.2)) x.1) := by
  rw [image,r.face_eq]

theorem scaled_fix (u : Option Slot) (g : Gal(E/ℚ)) :
    (Relative.constants (u.elim 1 r.packetRows) g).det =
    (Relative.scaled (u.elim 1 r.packetRows)).det := by
  have h : (Relative.constants (1 : Pairing (𝓞 E)) g).det =
      (Relative.scaled (1 : Pairing (𝓞 E))).det := by
    rw [Relative.constants,← RingHom.map_det,Relative.scaled,Matrix.det_smul,det_one,mul_one,
      map_pow,map_intCast]
  cases u with
  | none => exact h
  | some i =>
    change (Relative.constants (r.packetRows i) g).det = _
    simp only [Option.elim_some,packetRows]
    split
    next hi => rw [IntegralPair.constants_det,IntegralPair.scaled_det]
    next => exact h

theorem image_determinant (x : Board E F) :
    (r.image (r.cls F x)).det =
      ((Relative.scaled (r.sheetRows F (r.cellLabel F x.1 x.2))).det:E) := by
  rw [r.image_eq,← RingHom.map_det,sheetRows,r.scaled_fix]

theorem global_arch (i : Slot) (g : Gal(E/ℚ)) (hn : r.mark i ≠ 0) :
    archHeight r.z (r.globalMatrix i g 0) - archScalar (r.globalMatrix i g).det / 2 =
    archHeight (r.z ^ power (r.col g)) (r.mark i) := by
  let P := IntegralPair.make hn
  let f : Fin 2 → E := fun j => g.symm (r.mark i j)
  have hf : f ≠ 0 := by
    intro he
    exact hn (funext fun j => g.symm.injective ((congrFun he j).trans (map_zero _).symm))
  have h₀ : r.globalMatrix i g 0 = (fun j => (P.multiplier:E)*f j) := by
    funext j
    rw [globalMatrix,packetRows,dite_eq_left hn]
    exact P.constants_first g j
  have h₁ : (r.globalMatrix i g).det = (P.multiplier:E)^2 := by
    rw [globalMatrix,packetRows,dite_eq_left hn,← RingHom.map_det,P.constants_det,
      map_pow,map_intCast]
  have hh : height r.z f = _ := r.lifted_height g (r.mark i)
  have he : finiteHeight f = finiteHeight (r.mark i) :=
    finiteHeight_map g.symm.toRingHom (r.mark i)
  rw [h₀,h₁,arch_scalar r.signed_det hf P.multiplier_cast,archScalar_sq]
  rw [height,height,he] at hh
  linarith only [hh]

#print axioms image_determinant
#print axioms global_arch
end ErdosWoods.Comparison.Orders.Radicals
