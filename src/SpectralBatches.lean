import SpectralPulses

/-!
# Trace contacts by the gap between levels

At gap zero the diagonal contribution of each batch is half
the local different times the square of its order. Every strictly
positive gap contributes its scalar prime-power correlation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

def amplitude (z : ℝ) : ℝ := (A.step t z:ℕ)
def atLevel (p : Nat.Primes) (u : ℝ) (i : ℕ) : ℝ := A.amplitude t ((p.val:ℝ)^i*u)
def correlation (p : Nat.Primes) (e : ℕ) (u : ℝ) :=
  ∑ i ∈ range A.last, A.atLevel t p u (i+e) * A.atLevel t p u i / (p.val:ℝ)^(i+e)

end ErdosWoods.Comparison.Orders.Discount.Layout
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


variable (P : Prism v.resPrime E)

theorem batch_sum (u : ℝ) (i : ℕ) (f : Jets.Slot v.resPrime E → ℝ) :
    ((batch v A t u i).map f).sum =
      A.atLevel t v.resPrime u i * ∑ g, f (location v i g) := by
  rw [batch,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,
    Finset.sum_map_toList,mul_sum]
  simp only [Function.comp_apply,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  rfl

omit [IsGalois ℚ E] in
theorem prior_sum (s : Jets.Slot v.resPrime E) (L : List (Jets.Slot v.resPrime E)) :
    prior P s L = (L.map (contact P s)).sum := by
  induction L <;> simp_all

theorem batch_cross (u : ℝ) (i k : ℕ) :
    cross P (batch v A t u i) (batch v A t u k) =
      A.atLevel t v.resPrime u i * A.atLevel t v.resPrime u k *
        ∑ g, ∑ g', contact P (location v i g) (location v k g') := by
  rw [cross,batch_sum]
  simp_rw [prior_sum,batch_sum]
  rw [← mul_sum,mul_assoc]

theorem batch_interaction (hh : Homogeneous P) (u : ℝ) (i : ℕ) :
    interaction P (batch v A t u i) =
      Fintype.card Gal(E/ℚ) * (Descent.different v.resPrime E / 2) *
      (A.atLevel t v.resPrime u i * A.atLevel t v.resPrime u i / (v.resPrime.val:ℝ)^i) := by
  rw [interaction,batch_cross,same_level v P hh]
  ring

theorem batch_above (u : ℝ) (i e : ℕ) :
    cross P (batch v A t u (i+(e+1))) (batch v A t u i) =
      Fintype.card Gal(E/ℚ) * log v.resPrime.val *
      (A.atLevel t v.resPrime u (i+(e+1)) * A.atLevel t v.resPrime u i /
        (v.resPrime.val:ℝ)^(i+(e+1))) := by
  rw [batch_cross,lower_level v P (by omega : i < i+(e+1))]
  ring

theorem trace_interaction (hh : Homogeneous P) (hu : 1 ≤ u) :
    interaction P (traces v A t u) =
      Fintype.card Gal(E/ℚ) * (Descent.different v.resPrime E / 2 *
        A.correlation t v.resPrime 0 u +
        log v.resPrime.val * (∑ e ∈ range A.last, A.correlation t v.resPrime (e+1) u)) := by
  rw [interaction_perm P (trace_perm v A t hu),Haar.interaction_batches _ _ _
    (batch_nil v A t hu), mul_add,← mul_assoc,← mul_assoc]
  simp only [batch_interaction v A t P hh,batch_above,Layout.correlation,
    Nat.add_zero,mul_sum]

#print axioms trace_interaction
end ErdosWoods.Comparison.Orders.Radicals
