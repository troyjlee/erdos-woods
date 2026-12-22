import SelectedNullGamma

/-!
# Averaging the two kernels over complex embeddings

Each embedding induces a possibly different conjugation. Every such
conjugation swaps the same two signs, so the projected energy is unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open scoped ComplexConjugate

def complexEquiv (σ : E →+* ℂ) : Gal(E/ℚ) ≃ (E →+* ℂ) :=
    Equiv.ofBijective (fun x : Gal(E/ℚ) => σ.comp x.toRingHom) (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro x y he
        ext z
        exact σ.injective (RingHom.congr_fun he z)
      · rw [Embeddings.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])

def starAuto (σ : E →+* ℂ) : Gal(E/ℚ) := (complexEquiv σ).symm ((starRingEnd ℂ).comp σ)

theorem starAuto_apply (σ : E →+* ℂ) (x : E) :
    σ (starAuto σ x) = conj (σ x) := by
  let e := complexEquiv σ
  exact RingHom.congr_fun (e.apply_symm_apply ((starRingEnd ℂ).comp σ)) x

theorem starAuto_sq (σ : E →+* ℂ) : starAuto σ * starAuto σ = 1 := by
  ext x
  apply σ.injective
  rw [AlgEquiv.mul_apply,starAuto_apply,starAuto_apply,starRingEnd_apply,
    starRingEnd_apply,star_star]
  rfl

def meanGamma (a : Weight A E) :=
  (∑ σ : E →+* ℂ, boardGamma A (starAuto σ) a) / Module.finrank ℚ E

theorem mean_gamma (h : Null.Paired A w D H N f) :
    meanGamma A (r.strands A w) = Fintype.card Gal(E/ℚ) *
      (D * Null.arch .principal (D*H*N) (f .principal) (f .principal) +
        D * Null.arch .twisted (D*H*N) (f .twisted) (f .twisted)) := by
  simp only [meanGamma,fun σ : E →+* ℂ =>
    r.board_gamma A w (starAuto σ) (fun g => r.swapped g _ σ (starAuto_apply σ)) h]
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'

#print axioms mean_gamma
end ErdosWoods.Comparison.Orders.Radicals
