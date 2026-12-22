import SelectedNullInvolutions
import SelectedNullCol

/-!
# Frequencies of one hand have identical total contact against two-mode lines

This tests a general slot against the full absolute packet in the other
argument. Both directions of the Frobenius shift occur.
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


variable (z : Weight A E)

variable (v : FinPlace E) (P : Prism v.resPrime E)
open Relative (extend)


theorem own_eigen {p : Nat.Primes} (Q : Prism p E) (hh : Homogeneous Q)
    (i j : ℕ) (ι : E →+* ℂ_[p]) :
    ∃ a b : ℝ, ∀ τ : E →+* ℂ_[p],
    (∑ σ, contact Q (i,τ) (j,σ)) = a ∧
      ∑ σ, r.ink ι σ * contact Q (i,τ) (j,σ) = r.ink ι τ*b := by
  rcases lt_trichotomy i j with he|rfl|he
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 0 < n ∧ j = i+n := ⟨j-i,by omega,by omega⟩
    exact ⟨_,_,fun τ => ⟨later_sum Q i n τ hn,(r.ink_later Q i n ι τ hn).trans (mul_assoc ..)⟩⟩
  · exact ⟨different p E/(p.val:ℝ)^i,_,fun τ => ⟨(contact_sum Q (i,τ)).trans (hh.coeta (i,τ)),r.ink_same Q i ι τ hh⟩⟩
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 0 < n ∧ i = j+n := ⟨i-j,by omega,by omega⟩
    exact ⟨_,_,fun τ => ⟨earlier_sum Q τ he,(r.ink_earlier Q j n ι τ hn).trans (mul_assoc ..)⟩⟩

theorem prior_level (hh : Homogeneous P) (i j : ℕ) (g h : Gal(E/ℚ))
    (hg : r.shade g = r.shade h) (u : Bool → ℝ) :
    (∑ k, u (r.shade k) * contact P (location v i g) (location v j k)) =
    (∑ k, u (r.shade k) * contact P (location v i h) (location v j k)) := by
  obtain ⟨a,b,he⟩ := r.own_eigen P hh i j (extend v.embedding)
  have ev (g : Gal(E/ℚ)) :
      (∑ k, u (r.shade k) * contact P (location v i g) (location v j k)) =
        component .principal u*a + component .twisted u*(r.color g*b) := by
    let τ := embeddings (extend v.embedding) g
    have h₁ := (Equiv.sum_comp (embeddings (extend v.embedding))
      (fun σ => contact P (i,τ) (j,σ))).trans (he τ).1
    have h₂ := (Equiv.sum_comp (embeddings (extend v.embedding))
      (fun σ => r.ink (extend v.embedding) σ * contact P (i,τ) (j,σ))).trans (he τ).2
    have hic (g : Gal(E/ℚ)) :
        r.ink (extend v.embedding) (embeddings (extend v.embedding) g) = r.color g :=
      r.ink_comp _ _
    simp only [τ,hic] at h₂
    rw [← h₁,← h₂,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [r.decompose k u]
    change (_+_) * contact P (location v i g) (location v j k) =
      _ * contact P (location v i g) (location v j k) +
      _ * (_ * contact P (location v i g) (location v j k))
    ring
  rw [ev,ev,color,color,hg]

theorem prior_side (hh : Homogeneous P) (u : ℝ) (i : ℕ) (g h : Gal(E/ℚ))
    (hg : r.shade g = r.shade h) :
    prior P (location v i g) (enumerate v A (r.strands A w) u) =
    prior P (location v i h) (enumerate v A (r.strands A w) u) := by
  rw [prior_sum,prior_sum,enumerate_sum,enumerate_sum,sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_comm]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun j _ => r.prior_level v P hh i j g h hg fun b => w b I

#print axioms prior_side
end ErdosWoods.Comparison.Orders.Radicals
