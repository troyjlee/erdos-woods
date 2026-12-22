import SpectralMean
import SelectedSampleCosts

/-!
# Contact of two full levels of the common trace

Summing over all embeddings collapses the off-diagonal contact
to the valuation of ξ. The same-level sum is the local different.
The two formulas apply at every level, without a fixed cutoff.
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


variable (P : Prism v.resPrime E)

omit [IsGalois ℚ E] in
theorem earlier_sum {p : Nat.Primes} (Q : Prism p E) (τ : E →+* ℂ_[p]) (h : k < i) :
    (∑ σ, contact Q (i,τ) (k,σ)) = log p.val / (p.val:ℝ)^i := by
  have ne (σ : E →+* ℂ_[p]) (_ : σ ∈ univ) :
      Q.ev (i,τ) (Q.eta (k,σ)) ≠ 0 :=
    Q.ev_eta_ne (fun e => h.ne' (congrArg Prod.fst e))
  rw [← show Q.w (i,τ) (Q.xi k) = ∑ σ, contact Q (i,τ) (k,σ) by
    rw [Q.xi_eq_prod,Q.w_prod _ _ _ ne]; rfl]
  have hv := (VExact.natCast (p:=p.val) p.property.ne_zero).coe
  rw [padicValNat.self p.property.one_lt,Nat.cast_one,PadicComplex.coe_eq,map_natCast] at hv
  have hs : VExact p.val (Q.ev (i,τ) (Q.xi k)) 1 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.add_assoc] at hm
    rw [VExact,hm,norm_parameter Q k (m+1) τ (Nat.succ_pos _)]
    exact hv
  rw [Haar.discount Q _ hs,one_mul]

theorem lower_level (h : k < i) :
    (∑ g, ∑ g', contact P (location v i g) (location v k g')) =
      Fintype.card Gal(E/ℚ) * (log v.resPrime.val / (v.resPrime.val:ℝ)^i) := by
  have he (g : Gal(E/ℚ)) :
      (∑ g', contact P (location v i g) (location v k g')) =
        log v.resPrime.val / (v.resPrime.val:ℝ)^i := by
    rw [← earlier_sum P (embeddings (extend v.embedding) g) h]
    exact Equiv.sum_comp (embeddings (extend v.embedding)) (fun τ => contact P (location v i g) (k,τ))
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

theorem same_level (hh : Homogeneous P) (i : ℕ) :
    (∑ g, ∑ g', contact P (location v i g) (location v i g')) =
      Fintype.card Gal(E/ℚ) * (Descent.different v.resPrime E / (v.resPrime.val:ℝ)^i) := by
  have he (g : Gal(E/ℚ)) :
      (∑ g', contact P (location v i g) (location v i g')) =
        Descent.different v.resPrime E / (v.resPrime.val:ℝ)^i := by
    exact (Equiv.sum_comp (embeddings (extend v.embedding))
      (fun τ => contact P (location v i g) (i,τ))).trans
        ((contact_sum P (location v i g)).trans (hh.coeta _))
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

#print axioms same_level
#print axioms lower_level
end ErdosWoods.Comparison.Orders.Radicals
