import SelectedBillAggregate

/-!
# Initial common order and the signed archimedean bound
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}


open Trace Charges
variable [IsGalois ℚ E]

theorem common_arch (u : F.Piece → ℕ) (n : ℕ) :
    Cost.form (frequencyCost F) (fun x : Board E F => n*u x.2) =
      (Fintype.card Gal(E/ℚ):ℝ) * n^2 * F.arch u := by
  let a : Weight F E := fun _ I => n*u I
  have hs (i j : F.Piece) :
      shell F directAt i j + shell F reflectAt i j = shell F kernel i j := by
    simpa only [Null.principal_kernel,Null.Mode.sign,one_mul] using
      (shell_eq F .principal i j).symm
  have he (g : Gal(E/ℚ)) : boardGamma F g a =
      (Fintype.card Gal(E/ℚ):ℝ) * n^2 * F.arch u := by
    rw [boardGamma,Layout.arch,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [a,Nat.cast_mul,sum_const,card_univ,nsmul_eq_mul,← mul_add,hs]
    unfold shell
    ring
  change Cost.form _ (Function.uncurry a) = _
  rw [frequency_form,meanGamma]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

theorem start_fee :
    Design.initialCost (V.schedule r F) (frequencyCost F) =
      Symmetric.rank (2*m) * (2*(m:ℝ))^2 * Fintype.card Gal(E/ℚ) * F.arch (V.trace F) := by
  simp only [Design.initialCost,tally,Schedule.first,V.center_eq r F,
    common_arch F,sum_const,card_univ,nsmul_eq_mul,Symmetric.rank,Rows,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

def meshRemainder (p : ℕ) :=
  2 * ((p:ℝ)^2 * Symmetric.rank (2*m)) * |(r.lifts.degree : ℝ) * mixedFee s|

theorem charge_bound {p : ℕ} (h : m=n*p) :
    V.charge r F (frequencyCost F) n p ≤
      Symmetric.rank (2*m) * (2*(m:ℝ))^2 * Fintype.card Gal(E/ℚ) * F.arch (V.trace F) +
      Symmetric.J (2*m) * (r.lifts.degree * Infinity.total s) +
      meshRemainder r (m:=m) (s:=s) p +
      Design.error (Class E s) n (frequencyCost F) (V.extension r F) := by
  have h' := (V.schedule r F).bill_bound (frequencyCost F) h
    (V.supported r F (frequency_relevant F r))
  rw [signed,mixed] at h'
  rw [charge,V.start_fee r F,meshRemainder]
  linarith only [h']

#print axioms charge_bound
end Settings
end ErdosWoods.Comparison.Orders.Radicals
