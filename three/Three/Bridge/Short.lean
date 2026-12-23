import P.M85002

/-!
# Short lines in the depth-two interpolation

A parameter that changes only coordinates of depth one needs a line
of length M+1, because the substituted polynomial uses only the first
Witt digit. The propagation argument follows Project 11, P.M78561,
using its degree-one interpolation lemma from P.M62557 directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial
open w439130.w846084 w357961.w560388.w846893

private abbrev Digits := w158898 1 2
private abbrev First (K : Type) [Field K] :=
  supported K {v : v973332 Digits | v.1.2 = 0}

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem constant_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : ℤ) (j : ℕ) :
    ((z : WittVector p (v129527 K Digits))).coeff j ∈ First K := by
  have he := WittVector.map_coeff
    (C : K →+* MvPolynomial (v973332 Digits) K) (z : WittVector p K) j
  rw [map_intCast] at he
  rw [he]
  exact (First K).algebraMap_mem _

private theorem initial_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (f : MvPolynomial (Fin 1) ℤ) :
    (aeval (w317477 p Digits K) f).coeff 0 ∈ First K := by
  rw [← WittVector.constantCoeff_apply]
  induction f using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C,WittVector.constantCoeff_apply]
    exact constant_mem p K z 0
  | add x y hx hy =>
    rw [map_add,map_add]
    exact (First K).add_mem hx hy
  | mul_X x n hx =>
    rw [map_mul,map_mul]
    refine (First K).mul_mem hx ?_
    rw [aeval_X,WittVector.constantCoeff_apply]
    simp only [w317477,WittVector.coeff_mk]
    rw [dite_eq_left (by change 0 < 2; decide)]
    exact X_mem_supported.mpr rfl

variable [CharP K p] {ι : Type} {dep : ι → ℕ} {Ξ : ι → MvPolynomial (Fin 1) ℤ}

private theorem restricted (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (h : ∀ i, 1 < dep i → ∃ z, Ξ i = C z) (Q : v129527 K dep) :
    ev K dep (w600693.w596062 p 2 K dep Ξ) Q ∈ First K := by
  induction Q using MvPolynomial.induction_on with
  | C x =>
    rw [ev,aeval_C]
    exact (First K).algebraMap_mem _
  | add x y hx hy =>
    rw [map_add]
    exact (First K).add_mem hx hy
  | mul_X x n hx =>
    rw [map_mul]
    refine (First K).mul_mem hx ?_
    rw [ev, aeval_X, w600693.w596062, w600693.w763474]
    apply (First K).pow_mem
    by_cases hn : n.val.2 = 0
    · rw [hn]
      exact initial_mem p K _
    obtain ⟨z,hz⟩ := h n.val.1 (lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr hn) n.2)
    rw [hz,aeval_C]
    exact constant_mem p K z _

theorem short (M p : ℕ) [Fact p.Prime] (hp : M < p) (K : Type) [Field K]
    [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin 1) ℤ) (e₀ : ℕ) (T : Finset ι)
    (N θ θ' : ℝ) (Q : v129527 K dep) (hn : ∀ l, dep l ≤ 2)
    (hdeg : ∀ l, (Ξ l).totalDegree ≤ e₀) (hθ : 0 < θ) (hN : e₀*N ≤ M*θ)
    (hQ : Q ∈ w271546 p dep K 1 N)
    (h : ∀ i, 1 < dep i → ∃ z, Ξ i = C z)
    (hω : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ M) →
      Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ'+θ))
    (z : Fin 1 → ℤ) :
    Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ' := by
  refine w162881.2 fun I hI => ?_
  have hD : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ M) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => w230301.2 fun a ha => by
    have h1 := w230301.1 (w080979 I (hω ω h)) a ha
    have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a := w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (w600693.w596062 p 2 K dep Ξ) (D p K I Q) ∈ w271546 p (w158898 1 2) K 1 (M * θ) :=
    w606670.2 fun a ha => (w606670.1 (w600693.w288347 hn hdeg hD) a ha).trans hN
  have h0 := w200089 p K 1 M θ _ hp hθ.le (restricted p K h _) hsub fun ω h => w600693.w314584 hn ω (hind ω h)
  rw [← w600693.w079847 hn z, h0, map_zero]

end ErdosWoods.Three.Bridge
