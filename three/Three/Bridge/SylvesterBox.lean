import Three.Bridge.SylvesterEstimate
import Three.Bridge.SylvesterWeights

/-! # Elimination of the second Witt coordinate by one resultant -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three.Bridge.Side
open w439130.w846084 w357961.w560388.w846893
open MvPolynomial Finsupp
open Resultant (payment)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {Q : v129527 K Plane}
variable {d γ D M : ℕ}

private theorem low_budget (hd : 1 ≤ d) (hM : 0 < M) (h : γ ≤ (M+1)*D) :
    2*d*γ ≤ (2*d-1)*(M+1)^2*D := by
  have one : 2*d ≤ (2*d-1)*(M+1) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ M+1 by omega))
    omega
  exact (Nat.mul_le_mul one h).trans_eq (by ring)

private theorem budget (hd : 1 ≤ d) (hM : 0 < M) (h : γ ≤ (M+1)*D) {n : ℕ} (hn : n ≤ γ) :
    (n+n)*(d*γ) ≤ (2*d-1)*(M+1)^2*payment D n + n^2 := by
  unfold payment
  split
  · have x : (n+n)*(d*γ) ≤ (2*d-1)*γ^2+n^2 := by
      have first : (2*d-1)*γ^2 + γ^2 = 2*d*γ^2 := by
        rw [← Nat.succ_mul, show Nat.succ (2*d-1) = 2*d by omega]
      have a : n+γ ≤ 2*d*γ := by
        refine le_trans (show n+γ ≤ 2*γ by omega) (Nat.mul_le_mul_right _ (by omega))
      have b : n*(2*d*γ)+γ*(n+γ) ≤ n*(n+γ)+γ*(2*d*γ) := by
        have x := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr a) : (0:ℤ) ≤
          ((2*d*γ:ℕ):ℤ) - ((n+γ:ℕ):ℤ)) (sub_nonneg.mpr (Int.ofNat_le.mpr hn))
        push_cast at x
        exact_mod_cast (show (n:ℤ)*(2*d*γ)+γ*(n+γ) ≤ n*(n+γ)+γ*(2*d*γ)
          by linarith only [x])
      linarith only [b,first]
    refine x.trans (Nat.add_le_add_right ?_ _)
    rw [mul_assoc (2*d-1),←mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  · have x := Nat.mul_le_mul_left n (low_budget hd hM h)
    linarith only [x,Nat.zero_le (n^2)]

theorem eliminate [Infinite K] (hne : Q ≠ 0)
    (hd : 1 ≤ d) (hM : 0 < M) (hD : 0 < D) (h : γ ≤ (M+1)*D)
    (hQ : Q ∈ w271546 p _ K 1 (d*γ:ℕ)) (hv : degreeOf vertical Q ≤ γ)
    {c : ℝ} (hc : 0 ≤ c) (bound : w472901 (w652669 p c Q) low) :
    ∃ (ρ : ℕ) (R : v129527 K Plane), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K low ∧
      R ∈ w271546 p _ K 1 ((2*d-1)*(M+1)^2*ρ:ℕ) ∧
      ∀ q, w652669 p (c+D) Q ≤ q → w379328 p q ρ R := by
  obtain ⟨τ,ht,jet⟩ := is_form p 0 K
  obtain ⟨r,hr,rn,rs⟩ := span_low bound
  have ne : line τ Q ≠ 0 := fun h₀ =>
    hne (by rw [← line_zero τ jet Q,h₀,Polynomial.coeff_zero])
  obtain ⟨f,hf,g,hg,fn,gle,res⟩ := Resultant.select (span p Q c) (line τ)
    (line_const _) ⟨r,hr,rn,line_fixed ht rs⟩ (vertical_le hQ hv jet) (span_self hc) ne
  let n := (line τ f).natDegree
  have nle : n ≤ γ := vertical_le hQ hv jet f hf
  have cost (F : Polynomial (PlaneRing K)) (hF : F ∈ ({line τ f, line τ g} : Set _))
      (j : ℕ) (a : v174850 Plane) (ha : a ∈ (F.coeff j).support) :
      weight (fibreWeight p 0) a + j*p ≤ d*γ*p := by
    rcases hF with rfl|rfl
    · simpa using coefficients hQ hv jet 0 hf j a ha
    · simpa using coefficients hQ hv jet 0 hg j a ha
  by_cases hn : n = 0
  · refine ⟨D,f,hD,fun h => fn (by rw [h,map_zero]),constant_low ht jet _ hn,?_,?_⟩
    · refine w606670.2 fun a ha => ?_
      have le := cost _ (Set.mem_insert _ _) 0 a (by rwa [line_zero τ jet])
      rw [zero_mul,add_zero] at le
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
      refine (low_le 0 a).trans ?_
      have small : d*γ ≤ (2*d-1)*(M+1)^2*D :=
        (Nat.mul_le_mul_right γ (by omega : d ≤ 2*d)).trans (low_budget hd hM h)
      rw [mul_comm]
      exact_mod_cast le.trans (Nat.mul_le_mul_right p small)
    · intro q van I hI
      exact van (w846084.w531450 (add_le_add_right hI _) Q
        (w846084.w850731 (within hf) I))
  refine ⟨payment D n,_,Resultant.payment_pos hD (Nat.pos_of_ne_zero hn),res,
    line_supported ht jet _ _ rfl gle,?_,?_⟩
  · refine w606670.2 fun a ha => ?_
    have le := Resultant.degree (fibreWeight p 0) (d*γ*p) p cost (n:=n) a ha
    have broad := Nat.mul_le_mul_right p (budget hd hM h nle)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
    refine (low_le 0 a).trans ?_
    exact_mod_cast (show weight (fibreWeight p 0) a ≤ p*((2*d-1)*(M+1)^2*payment D n)
      by linarith only [le,broad])
  · intro q van
    refine Resultant.order (Nat.pos_of_ne_zero hn) hD ?_
    intro H hH j hj I hI
    have mem : H.coeff j ∈ w652669 p (c+j) Q := by
      rcases hH with rfl|rfl
      · exact coefficient_order jet hf j
      · exact coefficient_order jet hg j
    rw [Nat.cast_sub hj.le] at hI
    exact van (w846084.w531450 (by linarith) Q (w846084.w850731 mem I))

end ErdosWoods.Three.Bridge.Side
