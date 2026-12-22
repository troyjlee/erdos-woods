import LocalUnits
import LocalPole
import RelativeScalar
import SelectedPoles
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding

/-!
# The local parameters for the actual splitting field

Use the fixed embedding at each finite place. The nearest-root estimate
gives the exact first jet of U/ω−1 on a positive flag, and the two
branch embeddings send the same integral frame to the required axes.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected

namespace Local
variable {p e : ℕ} [hp : Fact p.Prime]

theorem depth_one (h : 0 < effWeight p e) : 1 ≤ depth p e := by
  rcases small_or_large hp.out with rfl|rfl|hl
  · have h4 : (4:ℝ) ≤ e := by exact_mod_cast positive_two h
    norm_num [depth,twelve]
    linarith
  · have h2 : (2:ℝ) ≤ e := by exact_mod_cast positive_three h
    norm_num [depth,twelve]
    linarith
  have he : 0 < (e:ℝ) := by rwa [effWeight_large hl] at h
  simp [depth,twelve,show p ≠ 2 by omega,show p ≠ 3 by omega]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast he.ne')

end Local

namespace Radicals
open Local
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) (v : FinPlace E)

def unitRoot : PadicAlgCl v.resPrime := v.embedding r.U / v.embedding (r.nearest v)

theorem unitRoot_pow : (r.unitRoot v)^12 = (q.value:PadicAlgCl v.resPrime) := by
  rw [unitRoot,div_pow,← map_pow,← map_pow,r.nearest_pow,r.root,map_one,div_one,map_ratCast]

theorem unitRoot_mul : r.unitRoot v * v.embedding (r.nearest v) = v.embedding r.U := by
  exact div_mul_cancel₀ _ (omega_jet r v.embedding (r.nearest_pow v)).val.ne

theorem distance_bound (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (he : 0 < q.z.factorization v.resPrime.val) :
    VBound v.resPrime.val (r.unitRoot v - 1)
      (depth v.resPrime.val (q.z.factorization v.resPrime.val)) := by
  have base := r.measured_nearest v hq ht he
  have hv := (omega_jet r v.embedding (r.nearest_pow v)).val
  rw [VExact,neg_zero,Real.rpow_zero] at hv
  have norm_eq : ‖r.unitRoot v - 1‖ = v.abv (r.U-r.nearest v) := by
    rw [← mul_one ‖_‖,← hv,← norm_mul,sub_mul,r.unitRoot_mul,one_mul,← map_sub,v.norm_embedding]
  have hpos : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  by_cases h : r.unitRoot v - 1 = 0
  · rw [h]
    exact VBound.zero
  apply (VExact.of_log (p:=v.resPrime.val) h).bound_iff.mpr
  rw [le_div_iff₀ (log_pos (by exact_mod_cast v.resPrime.property.one_lt)),norm_eq,
    depth,← Nat.factorization_def _ v.resPrime.property]
  exact base

theorem principal_unit (P : Prism v.resPrime r.coeff)
    (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1) (hw : 0 < rate q v.resPrime.val) :
    let c := depth v.resPrime.val (q.z.factorization v.resPrime.val)
    JExact (r.unitRoot v - 1) c (c-1) :=
  positive_exact (Relative.derivation P) hq rfl hw (r.unitRoot_pow v)
    (r.distance_bound v hq ht (rate_measured hw))

def axes (b : Bool) : FlagBasis (PadicAlgCl v.resPrime) :=
  (r.atRoot (r.nearest_pow v)).map
    ((r.branch v.embedding b).comp (algebraMap (𝓞 r.coeff) r.coeff))

theorem usable {s : Size} {x : Slot} (hx : x ∈ s.slots) {b : Bool} (hb : x.k = power b) :
    (r.axes v b).Usable (v.embedding r.z ^ x.k) (v.embedding (r.nearest v) ^ x.k) := by
  refine ⟨?_,?_,unity_jet (z_jet r v.embedding) _,unity_jet (omega_jet r v.embedding
    (r.nearest_pow v)) _,?_⟩
  · rw [hb]
    exact r.branch_fits v.embedding (r.nearest_pow v) b
  · exact FlagBasis.frame_jet _ _ _
  have h : ((v.embedding r.z)^x.k-((v.embedding r.z)^x.k)⁻¹)^2 = -1 := by
    rw [← neg_sub,neg_sq,← map_pow,← map_inv₀,← map_sub,r.slot_det hx,
      ← map_pow,r.determinant_unit,map_neg,map_one]
  have h₁ : VExact v.resPrime.val
      (((v.embedding r.z)^x.k-((v.embedding r.z)^x.k)⁻¹)^2) 0 := by
    rw [h]
    exact VExact.one.neg
  simpa using h₁.of_pow (by decide : 2 ≠ 0)

#print axioms principal_unit
#print axioms usable
end Radicals
end ErdosWoods.Comparison.Orders
