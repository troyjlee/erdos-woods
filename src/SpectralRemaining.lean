import SpectralDeterminant

/-!
# The two remaining finite terms of the local test

Recover the absolute different from the difference of the
total fee and half the contact. The common displacement is linear
in the sampled frequency with coefficient the length of the trace.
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
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i k : ℕ} (g : Gal(E/ℚ))
open ErdosWoods.Comparison.Orders.Symmetric (contact contact_comm interaction cross prior)


open Haar (Division base cuts)
open Filter
open scoped Topology

def squareMass (s : Size) : ℝ := ∑ b : Bool, (Finite.square s (power b):ℝ)

theorem residue_estimate {extra : Finset ℝ}
    (Y : Division (base v.resPrime) (cuts s v.resPrime extra)) :
    Y.estimate (r.residue v D (s:=s)) =
      r.lifts.degree * (Descent.different v.resPrime E / 4 * squareMass s) := by
  have he : r.residue v D (s:=s) =
      (fun u => Haar.fee D.Q (r.requests v s u) -
        (1/2) * interaction D.Q (r.requests v s u)) := by
    funext u
    rw [residue,Haar.fee]
    ring
  rw [he,Haar.Division.estimate_sub,Haar.Division.estimate_scale,r.estimate_fee v D,
    r.estimate_contact v D,Prices.fee,Descent.change,squareMass]
  simp only [Fintype.sum_bool]
  ring

theorem length_eq (u : ℝ) :
    ((traces v A t u).length : ℝ) = Fintype.card Gal(E/ℚ) *
      A.ordinary (fun I => (t I:ℝ)) v.resPrime u := by
  rw [traces,enumerate_length,sum_const,card_univ,nsmul_eq_mul]
  simp only [Layout.hits,sum_filter]
  rw [sum_comm,Layout.ordinary]
  congr 1

def displacement (q : Ratio) (u : ℝ) :=
  (traces v A t u).length * (u * flagRate q v.resPrime.val / 2)

theorem displacement_estimate (q : Ratio) :
    Y.estimate (displacement v A t q) =
      (Fintype.card Gal(E/ℚ) * (flagRate q v.resPrime.val / 2)) *
        Y.estimate (fun u => A.ordinary (fun I => (t I:ℝ)) v.resPrime u * u) := by
  rw [← Haar.Division.estimate_scale]
  refine Y.estimate_congr _ _ fun u _ => ?_
  rw [displacement,length_eq v A t u]
  ring

theorem displacement_limit (q : Ratio) {H N : ℕ} (h : A.Carries t H N) :
    Tendsto (fun m => (A.refineAt q v m).estimate (displacement v A t q)) atTop
      (𝓝 (Fintype.card Gal(E/ℚ) * (flagRate q v.resPrime.val / 2) * Trace.length H N)) := by
  simp_rw [displacement_estimate,← h.logarithmic_eq]
  exact (A.ordinary_limit q v _).const_mul _

#print axioms residue_estimate
#print axioms displacement_limit
end ErdosWoods.Comparison.Orders.Radicals
