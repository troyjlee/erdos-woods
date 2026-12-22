import SpectralSampling
import SpectralRebate

/-!
# Exact scalar costs of the integral representatives

At every active level the two inverse automorphisms cancel.
The shifted determinant then has the weighted integral of the same
constant field element on the whole interval.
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


open ErdosWoods.Comparison.Orders.Symmetric (depthShift)

def detValue (a : A.Label) :=
  -log (v.abv ((scaled (r.sheetRows A a)).det:E)) / 2

theorem depth_det {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I) :
    depthShift D.Q (r.plainAt v D s u) (location v i g) =
      r.detValue v A (r.cellLabel A g I) / (v.resPrime.val:ℝ)^i := by
  rw [depthShift,Prism.w,r.plain_at v A D g hi (fun _ => 0) 0 le_rfl,
    ← RingHom.map_det,D.Q.ev_of,location_emb v g i]
  let C := r.sheetRows A (r.cellLabel A g I)
  change -log ‖emb v g⁻¹ ((Relative.constants C g).det:E)‖ / (v.resPrime.val:ℝ)^i / 2 = _
  rw [emb_norm,inv_inv,Relative.constants,← RingHom.map_det]
  change -log (v.abv (g (g.symm ((scaled C).det:E)))) / (v.resPrime.val:ℝ)^i / 2 = _
  rw [g.apply_symm_apply,div_right_comm]
  rfl

theorem periodic_hits (hu : 1 ≤ u) (f : A.Piece → ℝ) (p : Nat.Primes) :
    (∑ I : A.Piece, ∑ i ∈ A.hits p u I, f I / (p.val:ℝ)^i) =
      A.periodic f p u := by
  simp only [Layout.hits,sum_filter]
  rw [sum_comm,Layout.periodic]
  refine sum_congr rfl fun i hi => ?_
  rw [A.step_hits f hu,sum_div]
  simp only [Layout.hits,mem_filter,hi,true_and,ite_div,zero_div]

def detTotal :=
  ∑ g : Gal(E/ℚ), A.average (fun I => t I * r.detValue v A (r.cellLabel A g I))

theorem determinant_eq (hu : 1 ≤ u) :
    r.determinant v A D t u =
      ∑ g : Gal(E/ℚ), A.periodic (fun I => t I * r.detValue v A (r.cellLabel A g I))
        v.resPrime u := by
  rw [determinant,traces,enumerate_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← periodic_hits A hu]
  refine sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_
  rw [r.depth_det v A D g hi,mul_div_assoc]

theorem determinant_estimate (sub : A.panelCuts v.resPrime ⊆ C) :
    Y.estimate (r.determinant v A D t) = r.detTotal v A t := by
  have he := Y.estimate_congr _ _ (fun u hu => r.determinant_eq v A D t (u:=u) hu.1)
  rw [he,Haar.Division.estimate_sum,detTotal]
  exact sum_congr rfl fun g _ => A.estimate_periodic _ _ Y sub

#print axioms determinant_estimate
end ErdosWoods.Comparison.Orders.Radicals
