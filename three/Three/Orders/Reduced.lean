import Three.Orders.Affine

/-!
# Short multipliers in the two-generator expansion

For an expression in the d-th power of (A,B), with A monic in X and
independent of Y, reduce the coefficient of B^d modulo A. Its degree
in Y is bounded because the leading Y-coefficient of B is a unit modulo A.
Move the discarded multiple of A into the expansion of one lower order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial Finset
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h d : ℕ} {g : K[X]} {P B : K[X][Y]}

namespace Expansion

private theorem reduce_coeffs (hg : g.Monic) (T : K[X][Y]) :
    ∃ R U : K[X][Y], T = R + C g * U ∧ ∀ i, (R.coeff i).degree < g.degree := by
  let R := ∑ i ∈ range (T.natDegree+1), C ((T.coeff i) %ₘ g) * Y^i
  have eq (j : ℕ) : R.coeff j = T.coeff j %ₘ g := by
    simp only [R,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
    split
    · rfl
    · next h => rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_modByMonic]
  have h : C g ∣ T - R := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    rw [coeff_sub,eq,modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨U,hu⟩ := h
  refine ⟨R,U,sub_eq_iff_eq_add'.mp hu,fun i => ?_⟩
  rw [eq]
  exact degree_modByMonic_lt _ hg

private def combination (g : K[X]) (B : K[X][Y]) (d : ℕ) (T : ℕ → K[X][Y]) :=
  ∑ i ∈ range (d+1), T i * (C g)^(d-i) * B^i

private theorem peel (hg : g.Monic) (B : K[X][Y]) (T : ℕ → K[X][Y]) (d : ℕ) :
    ∃ R : K[X][Y], ∃ S : ℕ → K[X][Y],
      combination g B (d+1) T = C g * combination g B d S + R * B^(d+1) ∧
      ∀ i, (R.coeff i).degree < g.degree := by
  obtain ⟨R,U,e,h⟩ := reduce_coeffs hg (T (d+1))
  let S := fun i => T i + if i = d then U*B else 0
  refine ⟨R,S,?_,h⟩
  have eq : combination g B d S = combination g B d T + U * B^(d+1) := by
    unfold combination
    simp only [S,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_range,
      Nat.lt_succ_self,↓reduceIte,Nat.sub_self,pow_zero,mul_one]
    rw [pow_succ']
    ring
  have low :
      (∑ i ∈ range (d+1), T i * C g^(d+1-i) * B^i) = C g * combination g B d T := by
    rw [combination,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show d+1-i=d-i+1 by omega,pow_succ]
    ring
  rw [eq]
  unfold combination at *
  rw [sum_range_succ,low,e,Nat.sub_self,pow_zero,mul_one]
  ring

private theorem peeled_degree {R Q : K[X][Y]}
    (hg : g.Monic) (hc : IsCoprime g B.leadingCoeff)
    (h : P.natDegree ≤ b) (e : P = C g * Q + R * B^d)
    (low : ∀ i, (R.coeff i).degree < g.degree) :
    R.natDegree ≤ b ∧ Q.natDegree ≤ b := by
  have hR (ne : R ≠ 0) : ¬g ∣ R.leadingCoeff * B.leadingCoeff^d := by
    intro div
    have hlt := low R.natDegree
    rw [coeff_natDegree] at hlt
    exact (natDegree_lt_natDegree (leadingCoeff_ne_zero.mpr ne) hlt).not_ge
      (natDegree_le_of_dvd (hc.pow_right.dvd_of_dvd_mul_right div) (leadingCoeff_ne_zero.mpr ne))
  have hT : (R * B^d).natDegree ≤ b := by
    by_contra! hbig
    have atTop := coeff_eq_zero_of_natDegree_lt (h.trans_lt hbig)
    rw [e,coeff_add,coeff_C_mul,coeff_natDegree,leadingCoeff_mul,leadingCoeff_pow] at atTop
    have div : g ∣ R.leadingCoeff * B.leadingCoeff^d := by
      rw [eq_neg_of_add_eq_zero_right atTop]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact hR (by rintro rfl; simp at hbig) div
  constructor
  · by_cases ne : R = 0
    · simp [ne]
    have nz : B^d ≠ 0 := by
      intro h0
      exact hR ne (by rw [← leadingCoeff_pow,h0];simp)
    rw [natDegree_mul ne nz] at hT
    omega
  rw [← natDegree_C_mul hg.ne_zero,← sub_eq_iff_eq_add.mpr e]
  exact natDegree_sub_le _ _ |>.trans (max_le h hT)

private theorem step (e : Expansion p h d (C g) B P) :
    Expansion p h (d+1) (C g) B (C g * P) := by
  obtain ⟨T,t,rfl⟩ := e
  rw [mul_sum]
  apply Expansion.sum
  intro i hi
  have u := mem_range.mp hi
  have z := Expansion.single (A:=C g) (B:=B) (show i ≤ d+1 by omega) (t i)
  convert z using 1
  rw [show d+1-i=d-i+1 by omega,pow_succ]
  ring

private theorem normalize (hg : g.Monic) (hc : IsCoprime g B.leadingCoeff)
    (t : Bound p g.natDegree B) (b d : ℕ) (T : ℕ → K[X][Y])
    (h : (combination g B d T).natDegree ≤ b)
    (size : Bound p (p*b+g.natDegree + d*g.natDegree) (combination g B d T)) :
    Expansion p (p*b+g.natDegree) d (C g) B (combination g B d T) := by
  induction d generalizing T with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at size
    simpa only [pow_zero,one_mul] using Expansion.base (A:=C g) (B:=B) (d:=0) size
  | succ d ih =>
    obtain ⟨R,S,e,low⟩ := peel hg B T d
    obtain ⟨hR,hS⟩ := peeled_degree hg hc h e low
    have bounded : Bound p (p*b+g.natDegree) R := by
      intro i hi
      have d₁ := natDegree_lt_natDegree hi (low i)
      have d₂ := Nat.mul_le_mul_left p ((le_natDegree_of_ne_zero hi).trans hR)
      omega
    have half := size.sub (bounded.mul (t.pow (d+1)))
    rw [e,add_sub_cancel_right] at half
    have next := half.cancel hg.ne_zero
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_sub_cancel] at next
    have u := step (ih S hS next)
    have v := Expansion.single (A:=C g) (B:=B) (le_refl (d+1)) bounded
    rw [Nat.sub_self,pow_zero,mul_one] at v
    rw [e]
    exact u.add v

/-- The multiplier degree depends on the Y-degree bound b, not on b
times the X-degree of the first generator. -/
theorem reduce (hg : g.Monic) (hc : IsCoprime g B.leadingCoeff)
    (t : Bound p g.natDegree B) (e : Expansion p h d (C g) B P)
    (deg : P.natDegree ≤ b) (size : Bound p (p*b+g.natDegree + d*g.natDegree) P) :
    Expansion p (p*b+g.natDegree) d (C g) B P := by
  obtain ⟨T,_,rfl⟩ := e
  exact normalize hg hc t b d T deg size

end Expansion

namespace Cubic

variable [Fact p.Prime] [CharP K p]

/-- Reduction is independent of the auxiliary jet construction and of
its weight for the exponent of Y. -/
theorem reduce_auxiliary (hp : 2 < p)
    (hA : P.natDegree ≤ b)
    (size : Bound p (p*b+p*3+d*(p*3)) P)
    (rep : Expansion p h d (first K p) (second K p) P) :
    Expansion p ((b+3)*p) d (first K p) (second K p) P := by
  let g := (form K)^p
  have dg : g.natDegree = p*3 := by unfold g;rw [natDegree_pow,form_deg]
  have reg : IsCoprime g ((derivative (form K))^p) :=
    (form_reg (p:=p) (K:=K) (by omega)).pow_left.pow_right
  have dn : derivative (form K) ≠ 0 := by
    intro eq
    have dv := (form_reg (p:=p) (K:=K) (by omega)).dvd_of_dvd_mul_right
      (y:=(1:K[X])) (by rw [eq];simp)
    have z := natDegree_le_of_dvd dv one_ne_zero
    rw [form_deg,natDegree_one] at z
    omega
  have co : IsCoprime g (second K p).leadingCoeff := by
    rw [second,leadingCoeff_linear (pow_ne_zero _ dn)]
    exact reg
  have wt : Bound p g.natDegree (second K p) := by rw [dg]; exact second_bound K p
  rw [← dg] at size
  have q := Expansion.reduce ((form_monic K).pow p) co wt rep hA size
  rw [natDegree_pow,form_deg,show p*b+p*3=(b+3)*p by ring] at q
  exact q

/-- Normalizing the multipliers lowers the degree bound from 2598p to 869p. -/
theorem reduced (hp : 866 < p) {x : K} (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], A.natDegree ≤ 866 ∧ Bound p (Count.limit p) A ∧
      atX x A = 1 ∧ Expansion p (869*p) 500 (first K p) (second K p) A := by
  obtain ⟨A,hA,small,e,rep⟩ := bounded hp hx
  refine ⟨A,hA,small,e,?_⟩
  exact reduce_auxiliary (by omega) hA (small.mono (by unfold Count.limit;omega)) rep

end Cubic

#print axioms Cubic.reduced
end ErdosWoods.Three.Orders
