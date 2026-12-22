import SelectedCascadeFrozen
/-! Finite Hermite algebra over an arbitrary coefficient ring. The cutoff is shared by all outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

def series (n : ℕ) (c : ℕ → R) (t : MvPolynomial D R) :=
  ∑ e : Fin n, C (c e.val) * t ^ e.val

def quadratic (B : Matrix D D R) :=
  ∑ i, ∑ j, C (B i j) * X i * X j

def packet (n : ℕ) (c : ℕ → R) (y : D → R) (B : Matrix D D R) :=
  (∏ i, series n c (C (y i) * X i)) * series n c (quadratic B)

def order (k : D → ℕ) : D →₀ ℕ := Finsupp.equivFunOnFinite.symm k

def entry (n : ℕ) (c : ℕ → R) (y : D → R) (B : Matrix D D R) (k : D → ℕ) :=
  (∏ i, ((k i).factorial : R)) * (packet n c y B).coeff (order k)

omit [Fintype D] in
theorem map_series (f : R →+* S) (n c) (t : MvPolynomial D R) :
    MvPolynomial.map f (series n c t) = series n (f ∘ c) (MvPolynomial.map f t) := by
  simp [series]

theorem map_entry (f : R →+* S) (n c) (y : D → R) (B k) :
    f (entry n c y B k) = entry n (f ∘ c) (f ∘ y) (B.map f) k := by
  simp only [entry,map_mul,map_prod,map_natCast,←coeff_map,packet,map_series,
    quadratic,map_sum,map_C,map_X,Matrix.map_apply,Function.comp_apply]

theorem order_apply (k : D → ℕ) (i) : order k i = k i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply k) i

theorem sum_term (y : D → R) (c : ℕ → R) {n} (f : D → Fin n) (k : D → ℕ) :
    (∏ i, C (c (f i).val) * (C (y i) * X i)^(f i).val).coeff (order k) =
      if ∀ i, (f i).val = k i then ∏ i, c (k i) * y i ^ k i else 0 := by
  have e : (order k = Finsupp.indicator univ (fun i _ => (f i).val)) ↔
      (∀ i, (f i).val = k i) := by
    rw [Finsupp.ext_iff]
    simp [order_apply,eq_comm]
  simp_rw [mul_pow,←mul_assoc,←map_pow,←map_mul]
  rw [prod_mul_distrib,←map_prod,coeff_C_mul,coeff_prod_X_pow]
  simp only [e]
  by_cases he : ∀ i, (f i).val = k i <;> simp [he]

theorem entry_plain {y : D → R} {k : D → ℕ} {n : ℕ}
    (hn : 0 < n) (hk : ∀ i, k i < n) (c : ℕ → R) (hc : ∀ i, (i.factorial : R) * c i = 1) :
    entry n c y 0 k = ∏ i, y i ^ k i := by
  have h0 : c 0 = 1 := by simpa using hc 0
  have hv : series n c (0 : MvPolynomial D R) = 1 := by
    rw [series, Fintype.sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp [h0]
    intro b hb
    simp [zero_pow (show b.val ≠ 0 from fun he => hb (Fin.ext he))]
  rw [entry,packet,show quadratic (0 : Matrix D D R) = 0 by simp [quadratic], hv,mul_one]

  unfold series
  rw [Fintype.prod_sum,coeff_sum,Fintype.sum_eq_single (fun i => (⟨k i,hk i⟩ : Fin n))]
  · rw [sum_term,ite_eq_left_iff.mpr (by simp),←prod_mul_distrib]
    simp [←mul_assoc,hc]
  intro f hf
  rw [sum_term]
  exact ite_eq_right (fun h => hf (funext fun i => Fin.ext (h i)))

#print axioms entry_plain
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
