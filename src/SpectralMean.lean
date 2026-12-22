import SpectralNarrow

/-!
# Centering the lifted contact form at one common profile

The offsets cancel the first moment of each column separately.
Consequently the two lists in the mean contact and in the determinant
correction can be replaced by one enumeration with the same trace
multiplicities for every automorphism.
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
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


open ErdosWoods.Comparison.Orders.Symmetric (cross cross_comm prior meanContact interaction
  depthShift J)

def traces (u : ℝ) := enumerate v A (fun _ I => t I) u

omit [IsGalois ℚ E] in
theorem depth_mean (h : A.Enough t) (hn : Even n) (I : A.Piece) :
    (n/2:ℝ) * r.primaries A g I + r.offsets A t n g I = (n:ℝ) * t I := by
  have he := A.offset_add h n (r.cellLabel A g I)
  have hh : ((n/2:ℕ) : ℝ) = (n/2:ℝ) := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp hn)
  have e : (r.offsets A t n g I:ℝ) + (↑(n/2:ℕ):ℝ) * r.primaries A g I =
      (n:ℝ) * t I := by exact_mod_cast he
  rw [add_comm,← hh,e]

theorem mean_sum (h : A.Enough t) (hn : Even n) (hu : 1 ≤ u)
    (f : Jets.Slot v.resPrime E → ℝ) :
    (n/2:ℝ) * ((r.requests v s u).map f).sum +
      ((enumerate v A (r.offsets A t n) u).map f).sum =
      (n:ℝ) * ((traces v A t u).map f).sum := by
  rw [((r.request_perm v A hu).map f).sum_eq,traces,enumerate_sum,enumerate_sum,enumerate_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun I _ => sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← add_mul,r.depth_mean A t n g h hn I,mul_assoc]

theorem mean_cross (h : A.Enough t) (hn : Even n) (hu : 1 ≤ u)
    (P : Prism v.resPrime E) (L : List (Jets.Slot v.resPrime E)) :
    (n/2:ℝ) * cross P (r.requests v s u) L +
      cross P (enumerate v A (r.offsets A t n) u) L =
      (n:ℝ) * cross P (traces v A t u) L :=
  r.mean_sum v A t n h hn hu (fun i => prior P i L)

theorem mean_contact (h : A.Enough t) (hn : Even n) (hu : 1 ≤ u)
    (P : Prism v.resPrime E) :
    meanContact P (r.requests v s u) (enumerate v A (r.offsets A t n) u) n =
      (n:ℝ)^2 * interaction P (traces v A t u) := by
  let L := r.requests v s u
  let H := enumerate v A (r.offsets A t n) u
  let W := traces v A t u
  have hL := r.mean_cross v A t n h hn hu P L
  have hH := r.mean_cross v A t n h hn hu P H
  have hW := r.mean_cross v A t n h hn hu P W
  rw [cross_comm P L H] at hH
  rw [cross_comm P L W,cross_comm P H W] at hW
  unfold meanContact interaction
  linear_combination (n:ℝ)/4*hL + 1/2*hH + (n:ℝ)/2*hW

theorem expense (h : A.Enough t) (hn : Even n) (hu : 1 ≤ u)
    (P : Prism v.resPrime E) (F : Jets.Slot v.resPrime E → Pairing P.R) (x : ℝ) :
    Jet.expense P F (r.requests v s u) (enumerate v A (r.offsets A t n) u) x n =
      J n * (x - interaction P (r.requests v s u) / 2) +
        Symmetric.rank n * (n:ℝ)^2 *
          (interaction P (traces v A t u) + ((traces v A t u).map (depthShift P F)).sum) := by
  rw [Jet.expense,Jet.clearance,r.mean_contact v A t n h hn hu,
    r.mean_sum v A t n h hn hu]
  ring

#print axioms expense
end ErdosWoods.Comparison.Orders.Radicals
