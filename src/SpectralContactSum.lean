import SpectralPrimeSum

/-!
# Total trace contact on any compatible system of panels

All cross-level terms combine to the scalar factorial cost.
Same-level contacts are the squared-order discriminant term, with
the normalization of a full absolute set of embeddings.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField Finset Real OAI.NumberTheory.Beal
open scoped Classical

theorem Division.estimate_sum {B : Band} {C : Finset ℝ} (Y : Division B C)
    {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) :
    Y.estimate (fun u => ∑ i ∈ S, f i u) = ∑ i ∈ S, Y.estimate (f i) := by
  simp only [Division.estimate,mul_sum]
  rw [sum_comm]

end ErdosWoods.Comparison.Orders.Haar
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

variable {H N : ℕ}

theorem Carries.large {A : Layout s} {t : A.Piece → ℕ} (h : A.Carries t H N) :
    H*N < 2^A.last := by
  have he : A.domain.hi ≤ (2:ℝ)^A.last := A.has_bound.choose_spec
  rw [h.1] at he
  exact_mod_cast he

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


variable {H N : ℕ} (P : Prism v.resPrime E)

theorem trace_estimate (hh : Homogeneous P) (h : A.Carries t H N)
    (sub : A.panelCuts v.resPrime ⊆ C) :
    Y.estimate (fun u => interaction P (traces v A t u)) =
      Fintype.card Gal(E/ℚ) *
        (Descent.different v.resPrime E / 2 * Trace.squares H N +
          Trace.localContact H N A.last v.resPrime.val) := by
  have he := Y.estimate_congr _ _ (fun u hu =>
    trace_interaction v A t P hh (u:=u) hu.1)
  rw [he,Haar.Division.estimate_scale,Haar.Division.estimate_add,
    Haar.Division.estimate_scale,h.correlation_estimate _ _ _ sub,pow_zero,Trace.pair_one,
    Haar.Division.estimate_scale,Haar.Division.estimate_sum]
  unfold Trace.localContact
  simp only [fun e => h.correlation_estimate v.resPrime e Y sub]

def localDifferent (E : Type) [Field E] [NumberField E] (B : Finset ℕ) :=
  ∑ v ∈ points E B, v.place.weight * Descent.different v.resPrime E

variable {B : Finset ℕ}

theorem trace_global (h : A.Carries t H N) (hB : Trace.Covers B H N)
    (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    (hh : ∀ v, Homogeneous (Q v))
    {cuts : FinPlace E → Finset ℝ}
    (W : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))
    (sub : ∀ v, A.panelCuts v.resPrime ⊆ cuts v) :
    (∑ v ∈ points E B, v.place.weight *
      (W v).estimate (fun u => interaction (Q v) (traces v A t u))) =
      Fintype.card Gal(E/ℚ) *
        (localDifferent E B / 2 * Trace.squares H N + Trace.contact H N) := by
  simp_rw [fun v => trace_estimate v A t (W v) (Q v) (hh v) h (sub v)]
  rw [← Trace.local_sum hB h.large,← weight_sum E hB.1,localDifferent,sum_div,sum_mul,
    ← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun v _ => by ring

#print axioms trace_global
end ErdosWoods.Comparison.Orders.Radicals
