import Three.Bridge.Tight
import Three.Bridge.SylvesterBox

/-! # Interpolation on a line with a vertical degree bound -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893
open private dropOne degree_pow order_pow orders from Three.Bridge.Tight

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]

private theorem first {Q : v129527 K Plane} {γ M r d : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ w271546 p _ K 1 (d*γ:ℕ))
    (hr : 0 < r) (hd : 0 < d) (hrγ : r ≤ γ)
    (hf : γ + 1 ≤ (16*M*(2*M+1))*r) (hp : 8*d*(2*M+1)^2 ≤ p) :
    w472901 (w652669 p (2*r) Q) Side.low := by
  have start : w472901 (w652669 p 0 Q) Set.univ :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [v957260], by rw [w379477]; rfl⟩,
     hQ, by simp [MvPolynomial.supported_univ]⟩
  have eq : Set.univ \ ({vertical} : Set Var) = Side.low := by
    ext v
    change (_ ∧ v ≠ vertical) ↔ v.1.2 = 0
    refine ⟨fun h => ?_,fun h => ⟨Set.mem_univ _,?_⟩⟩
    · by_contra bad
      exact h.2 (Side.top_val ⟨v,bad⟩)
    · rintro rfl
      exact Nat.one_ne_zero h
  have h₁ : d*γ + 1 ≤ d*(16*M*(2*M+1))*r := by
    rw [mul_assoc d _ r]
    exact le_trans (by rw [mul_add,mul_one];omega) (Nat.mul_le_mul_left d hf)
  have h₂ : d*(16*M*(2*M+1)) ≤ p := by
    refine le_trans ?_ hp
    rw [sq,←mul_assoc (8*d),←mul_assoc d]
    refine Nat.mul_le_mul_right _ ?_
    exact le_trans (le_of_eq (by ring : d*(16*M) = 8*d*(2*M))) (Nat.mul_le_mul_left _ (by omega))
  have out := dropOne p K 1 1 Set.univ vertical Q 0 (d*γ) r (d*(16*M*(2*M+1)))
    (fun _ _ _ _ _ => trivial) (show 1 ≠ (0:ℕ) by decide) hγ hr
    (hrγ.trans (Nat.le_mul_of_pos_left _ hd)) h₁ (by simpa) start
  rwa [zero_add,eq] at out

private theorem thinRoots {M d : ℕ} (hM : 0 < M) (hd : 2 ≤ d)
    (hp : 8*d*(2*M+1)^2 ≤ p)
    {θ : ℝ} {Q : v129527 K Plane} (ht : 0 < θ)
    (hQ : Q ∈ w271546 p _ K 1 ((M*θ)*d)) (hv : (degreeOf vertical Q:ℝ) ≤ M*θ)
    (hω : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*d-1)*(M+1)^2:ℕ)) →
      Q ∈ w084218 _ K (w664217 p K ω) 1 θ) : Q = 0 := by
  by_contra ne
  obtain ⟨i,γ,r,δ,hi,hr,hδ,hrγ,_,hγ,ht',hf,he⟩ := orders hM ht
  have dg : Q ^ i ∈ w271546 p _ K 1 (d*γ:ℕ) := by
    apply w606670.2
    intro a ha
    refine (w606670.1 (degree_pow hQ hi) a ha).trans ?_
    rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg d))
  have dv : degreeOf vertical (Q^i) ≤ γ := by
    apply (degreeOf_pow_le ..).trans
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) ?_
    rwa [mul_left_comm]
  have basic := first (pow_ne_zero _ ne) dg hr (by omega) hrγ hf hp
  have hmul : γ ≤ (M+1)*(2*δ) := by
    exact le_trans (Nat.le_of_succ_le he) (by nlinarith only [Nat.zero_le δ])
  obtain ⟨ρ,R,pos,hR,h₀,deg,rows⟩ := Side.eliminate (pow_ne_zero _ ne)
    (by omega : 1 ≤ d) hM (by omega : 0 < 2*δ) hmul dg dv (by positivity) basic
  have sm : (2*d-1)*(M+1)^2 < p := lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show M+1 ≤ 2*M+1 by omega) 2))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))) hp
  refine hR (w200089 p K 1 ((2*d-1)*(M+1)^2) (ρ:ℝ) R
    sm (by positivity) h₀ ?_ fun ω h => ?_)
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using deg
  let q := RingHom.ker (ev K (w158898 1 2) (w664217 p K ω))
  have big : Q ^ i ∈ w084218 _ K (w664217 p K ω) 1 (i * θ) := by
    refine Submodule.mem_comap.2 ?_
    rw [AlgHom.toLinearMap_apply,map_pow]
    exact order_pow (Submodule.mem_comap.1 (hω ω h)) hi
  have van : w652669 p (2*r+δ+δ) (Q^i) ≤ q := by
    apply Ideal.span_le.2
    rintro _ ⟨I,hI,rfl⟩
    exact RingHom.mem_ker.2 ((w162881.1 big) I (hI.trans ht'))
  have zero := rows q (by
    rw [show 2*(r:ℝ)+((2*δ:ℕ):ℝ) = 2*r+δ+δ by push_cast;ring]
    exact van)
  exact w162881.2 fun I hI => RingHom.mem_ker.1 (zero I hI)

omit [IsAlgClosed K] [CharP K p] in
/-- Specialization of the line-substitution argument in M78561. -/
theorem thinLine (M d p : ℕ) [Fact p.Prime] (hM : 0 < M) (hd : 2 ≤ d) (hp : 8*d*(2*M+1)^2 ≤ p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin 1) ℤ) (T : Finset ι)
    (N θ θ' : ℝ) (Q : v129527 K dep) (hn : ∀ l, dep l ≤ 2)
    (hΞ : ∀ l, (Ξ l).totalDegree ≤ d) (ht : 0 < θ) (h0 : 0 ≤ N) (hN : N ≤ M * θ)
    (hQ : Q ∈ w271546 p dep K 1 N)
    (hω : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*d-1)*(M+1)^2:ℕ)) →
      Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) :
    ∀ z : Fin 1 → ℤ, Q ∈ w084218 dep K
      (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ' := by
  intro z
  refine w162881.2 fun I hI => ?_
  have deg : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans
      (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have small : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*d-1)*(M+1)^2:ℕ)) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ :=
    fun ω h => w230301.2 fun a ha => by
      have a₁ := w230301.1 (w080979 I (hω ω h)) a ha
      have a₂ : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
        w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
      linarith
  have cost : ev K dep (w600693.w596062 p 2 K dep Ξ) (D p K I Q) ∈
      w271546 p Plane K 1 ((M*θ)*d) :=
    w606670.2 fun a ha => (w606670.1 (w600693.w288347 hn hΞ deg) a ha).trans
      ((mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg d)).trans_eq (mul_comm ..))
  have zero := thinRoots hM hd hp ht cost ((verticalDegree hn deg h0).trans hN)
    (fun ω h => w600693.w314584 hn ω (small ω h))
  rw [← w600693.w079847 hn z,zero,map_zero]

#print axioms thinLine
end ErdosWoods.Three.Bridge
