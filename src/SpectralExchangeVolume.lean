import SpectralPair

/-!
# A volume certificate for exchanges at every positive level

After matching the old and new orders, the diagonal blocks have
constant signs and one off-diagonal block vanishes. This description
survives restriction to an arbitrary active level.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {X : Type}
variable {μ : Type} [Fintype μ]
  {q : ι → ℕ} {o : κ → ℕ} {f : ν → ℕ} {g : μ → ℕ}
open Sum (inl inr)

namespace Adapted
def UnitVolume (T : Adapted E q o) : Prop := ∀ j, T.volume j ^ 2 = 1

omit [Fintype κ] in
theorem UnitVolume.regular {T : Adapted E q o} (h : T.UnitVolume) : T.Regular := by
  intro j h0
  have hh := h j
  simp [h0] at hh

omit [Fintype ν] in
theorem UnitVolume.trans {T : Adapted E q o} {U : Adapted E o f}
    (ht : T.UnitVolume) (hu : U.UnitVolume) : (T.trans U).UnitVolume := by
  intro j
  rw [volume_trans,mul_pow,ht,hu,mul_one]

omit [Fintype κ] [Fintype μ] in
theorem UnitVolume.pair {T : Adapted E q o} {U : Adapted E f g}
    (ht : T.UnitVolume) (hu : U.UnitVolume) : (T.pair U).UnitVolume := by
  intro j
  rw [volume_pair,mul_pow,ht,hu,mul_one]

omit [Fintype κ] in
theorem two_blocks (T : Adapted E (Sum.elim q f) o) {d : E} (hd : d ^ 2 = 1)
    (l : ∀ i k, T.M (T.e (inl i)) (inl k) = if i = k then d else 0)
    (r : ∀ i k, T.M (T.e (inr i)) (inr k) = if i = k then 1 else 0)
    (h : (∀ i k, T.M (T.e (inl i)) (inr k) = 0) ∨
         (∀ i k, T.M (T.e (inr i)) (inl k) = 0)) :
    T.UnitVolume := by
  intro j
  let B : Matrix (Active q j) (Active f j) E :=
    of (fun i k => T.M (T.e (inl i.val)) (inr k.val))
  let C : Matrix (Active f j) (Active q j) E :=
    of (fun i k => T.M (T.e (inr i.val)) (inl k.val))
  have he : (T.minor j).submatrix (parts q f j) (parts q f j) =
      fromBlocks (d • (1 : Matrix (Active q j) _ E)) B C 1 := by
    ext (i|i) (k|k)
    · rw [fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,one_apply]
      change T.M (T.e (inl i.val)) (inl k.val) = _
      simp [l,Subtype.ext_iff]
    · rfl
    · rfl
    · rw [fromBlocks_apply₂₂,one_apply]
      change T.M (T.e (inr i.val)) (inr k.val) = _
      simp [r,Subtype.ext_iff]
  rw [volume_reindex _ j (parts q f j),he]
  rcases h with hb|hc
  · have he : B = 0 := by ext i k; exact hb i.val k.val
    rw [he,det_fromBlocks_zero₁₂,det_smul,det_one,det_one,mul_one,mul_one,← pow_mul,
      Nat.mul_comm,pow_mul,hd,one_pow]
  · have he : C = 0 := by ext i k; exact hc i.val k.val
    rw [he,det_fromBlocks_zero₂₁,det_smul,det_one,det_one,mul_one,mul_one,← pow_mul,
      Nat.mul_comm,pow_mul,hd,one_pow]

#print axioms two_blocks
end Adapted
end ErdosWoods.Comparison.Orders.Filtration
