import SelectedBillExterior

/-!
# The complete archimedean charge, normalized by the symmetric moment

The first error factor depends only on the round count and the original
marked layout. The second is linear in the width-tail tolerance.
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


open Charges Extension.Request

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] {M p : ℕ}

def clipError (s : Size) (n : ℕ) :=
    3 * |(r.lifts.degree:ℝ)*mixedFee s| / (n:ℝ)^2

def widthFactor (E : Type) [Field E] [NumberField E] (A : Layout s) (M n : ℕ) :=
    (4 + 24*(n:ℝ)*Fintype.card (Class E s)) *
      48 * A.domain.hi * (Fintype.card Gal(E/ℚ):ℝ)^2 * (M:ℝ)^2

theorem mesh_le (hm : m=n*p) (hn : 0<n) :
    meshRemainder r (m:=m) (s:=s) p ≤ Symmetric.J (2*m)*clipError r s n := by
  have h := Symmetric.J_bound (2*m)
  rw [meshRemainder,clipError,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
  simp only [Nat.cast_mul,Nat.cast_ofNat,hm] at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg ((r.lifts.degree:ℝ)*mixedFee s))]

theorem overhead_le (hf : F.Narrow) (h : 4*A.domain.hi ≤ V.H)
    (he : 0 ≤ V.ε) (hz : Z ≤ m*M) :
    overhead (frequencyCost F) (V.extension r F) ≤
      Symmetric.J (2*m) * 48 * A.domain.hi * (Fintype.card Gal(E/ℚ):ℝ)^2 * (M:ℝ)^2 * V.ε := by
  have h₁ := V.exterior_bound r F hf h
  have h₂ := Symmetric.J_bound (2*m)
  have h₃ : (Z:ℝ)^2 ≤ ((m:ℝ)*M)^2 := by exact_mod_cast Nat.pow_le_pow_left hz 2
  have ha := A.domain.hi_pos
  have hp : 0 ≤ Symmetric.rank (2*m) := by unfold Symmetric.rank; positivity
  rw [overhead]
  have hc : (Fintype.card (Rows (2*m)):ℝ) = Symmetric.rank (2*m) := by
    simp [Rows,Symmetric.rank]
  rw [hc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) hp).trans ?_
  let T := A.domain.hi * (Fintype.card Gal(E/ℚ):ℝ)^2 * V.ε
  have ht : 0 ≤ T := by unfold T;positivity
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hp ht)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg (M:ℝ)) ht)
  unfold T at h₄ h₅
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h₄ h₅ ⊢
  linarith only [h₄,h₅]

theorem bill_price (hm : m=n*p) (hn : 0<n) (hf : F.Narrow)
    (h : 4*A.domain.hi ≤ V.H) (he : 0 ≤ V.ε) (hz : Z ≤ m*M) :
    V.charge r F (frequencyCost F) n p ≤
      Symmetric.rank (2*m) * (2*(m:ℝ))^2 * Fintype.card Gal(E/ℚ) * F.arch (V.trace F) +
      Symmetric.J (2*m) * (r.lifts.degree * Infinity.total s) +
      Symmetric.J (2*m) * (clipError r s n + widthFactor E A M n * V.ε) := by
  have hu := V.overhead_le r F hf h he hz
  have hv := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (4 + 24*(n:ℝ)*Fintype.card (Class E s)) by positivity)
  refine (V.charge_bound r F hm).trans ?_
  unfold Design.error Design.loss widthFactor
  linarith only [mesh_le r (s:=s) hm hn,hv]

#print axioms bill_price
end Settings
end ErdosWoods.Comparison.Orders.Radicals
