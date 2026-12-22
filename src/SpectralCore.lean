import SpectralCarry

/-!
# Rational endpoints of the common core

The exact division introduces no endpoints besides the two boundary
values and the prescribed cuts. Thus every nonzero order and both
families of labels can be recorded on one rational partition.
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

variable {H N : ℕ}

def Rational : Prop :=
  ∀ I : A.Piece, (∃ a : ℚ, (a:ℝ) = I.val.lo) ∧ (∃ b : ℚ, (b:ℝ) = I.val.hi)

theorem endpoint_rat {x : ℝ} (hx : x ∈ Haar.endpoints s) : ∃ a : ℚ, (a:ℝ) = x := by
  simp only [Haar.endpoints, mem_union, mem_insert, mem_singleton, mem_biUnion] at hx
  rcases hx with ((rfl|rfl)|⟨u,_,rfl|rfl⟩)|⟨_,_,I,_,rfl|rfl⟩
  · exact ⟨6-s.width, by norm_cast⟩
  · exact ⟨6+s.width, by norm_cast⟩
  · exact ⟨u.a, by norm_cast⟩
  · exact ⟨u.b, by norm_cast⟩
  · exact ⟨I.A/20, by push_cast; rfl⟩
  · exact ⟨I.B/20, by push_cast; rfl⟩

theorem make_rational (hH : limit s ≤ H) (C : Finset ℝ)
    (hC : ∀ x ∈ C, ∃ a : ℚ, (a:ℝ) = x) :
    (make s H (by exact_mod_cast hH) (integers H ∪ C)).Rational := by
  let B := make s H (by exact_mod_cast hH) (integers H ∪ C)
  have good {x : ℝ} (hx : x ∈ insert B.domain.lo
      (insert B.domain.hi (Haar.endpoints s ∪ B.extra))) : ∃ a : ℚ, (a:ℝ) = x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨1, by rw [B.start, Rat.cast_one]⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨H, by rw [Rat.cast_natCast]; rfl⟩
    rcases mem_union.mp hx with hx|hx
    · exact endpoint_rat hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨n,_,rfl⟩ := mem_image.mp hx
      exact ⟨n, by norm_cast⟩
    · exact hC x hx
  intro I
  have h : Exact B.cells := division_exact _ _
  exact ⟨good (h I.val I.property).1, good (h I.val I.property).2⟩

theorem rational_core (s : Size) :
    ∃ A : Layout s, A.domain.hi = (limit s:ℝ) ∧ A.Narrow ∧ A.Rational := by
  let B := make s (limit s) le_rfl (integers (limit s) ∪ ∅)
  exact ⟨B, rfl, B.narrow subset_union_left, make_rational le_rfl _ (by simp)⟩

#print axioms rational_core
end ErdosWoods.Comparison.Orders.Discount.Layout
