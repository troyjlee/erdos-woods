import OrdersFaceIdentity

/-!
# Extending local predictions and pivots by zero outside a block
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open Finset NumberField Real Matrix
open scoped Classical
variable {K R U : Type} [Field K] [NumberField K] [Fintype R] [Fintype U]
  {M : Matrix R R (𝓞 K)} {N : Matrix U U (𝓞 K)} {p : R → Finset R} {q : U → Finset U}
  {e : R ↪ U}

structure Block (M : Matrix R R (𝓞 K)) (N : Matrix U U (𝓞 K))
    (p : R → Finset R) (q : U → Finset U) (e : R ↪ U) : Prop where
  on : ∀ i j, N (e i) (e j) = M i j
  off : ∀ i j, j ∉ Set.range e → N (e i) j = 0
  prior : ∀ i j, j ∈ p i → e j ∈ q (e i)

namespace Block
variable (H : Block M N p q e)

def lift {A : Type} [Zero A] (e : R ↪ U) (c : R → A) :=
  Function.extend e c (fun _ => 0)

omit [Fintype R] [Fintype U] in
theorem outside {A : Type} [Zero A] (c : R → A) (j) (hj : j ∉ Set.range e) :
    lift e c j = 0 := Function.extend_apply' _ _ j hj

theorem total {A : Type} [Semiring A] (e : R ↪ U) (c : R → A) (x : U → A) :
    ∑ j, lift e c j * x j = ∑ j, c j * x (e j) := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by simp [outside c j hj])
    (fun i => by rw [lift,e.injective.extend_apply])

include H
omit [NumberField K] [Fintype R] [Fintype U] in
theorem prior_lift {A : Type} [Zero A] {c : R → A} {i : R}
    (h : ∀ j, j ∉ p i → c j = 0) (u : U) (hu : u ∉ q (e i)) :
    lift e c u = 0 := by
  by_cases h₀ : u ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h₀
    rw [lift,e.injective.extend_apply,h j (fun hj => hu (H.prior _ _ hj))]
  exact outside _ _ h₀

omit [NumberField K] in
theorem witness {P : Nat.Primes} {s t : R → ℕ} (h : Tensor.Witness P M p s t)
    {s' : U → ℕ} (hs : ∀ i, s' (e i) = s i) (i) (hi : 0 < t i) :
    ∃ (c : U → 𝓞 K) (d : 𝓞 K), d ≠ 0 ∧ |(Algebra.norm ℤ d : ℝ)| < P.val ∧
      (∀ r, r ∉ q (e i) → c r = 0) ∧
      ∀ y, s' y < t i → d * N (e i) y = ∑ r, c r * N r y := by
  obtain ⟨c,d,hd,hb,hc,hy⟩ := h i hi
  refine ⟨lift e c,d,hd,hb,H.prior_lift hc,fun y h₀ => ?_⟩
  rw [total e c (fun r => N r y)]
  by_cases h₁ : y ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h₁
    simp only [H.on]
    exact hy _ (by rwa [hs] at h₀)
  simp [fun j => H.off j y h₁]

omit [NumberField K] in
theorem estimate {w : R → ℝ} {D : R → Sweep.Emb K → ℝ} (h : Predicted M p w D)
    {v : U → ℝ} (hw : ∀ i, v (e i) = w i) (i : R) (σ : Sweep.Emb K) :
    ∃ c : U → ℂ, (∀ j, j ∉ q (e i) → c j = 0) ∧
      ∑ y, ‖(σ (N (e i) y:K) - ∑ j, c j * σ (N j y:K)) * (exp (v y):ℂ)‖^2 ≤
        exp (2 * D i σ) := by
  obtain ⟨c,hc,hy⟩ := h i σ
  refine ⟨lift e c,H.prior_lift hc,?_⟩
  have he (y) : ∑ j, lift e c j * σ (N j y:K) = ∑ j, c j * σ (N (e j) y:K) :=
    total e c (fun j => σ (N j y:K))
  simp only [he]
  refine le_trans (le_of_eq ?_) hy
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro y hy'
    simp [fun j => H.off j y hy']
  · intro j
    simp only [H.on,hw]

#print axioms witness
#print axioms estimate
end Block
end ErdosWoods.Comparison.Orders.Tree.Sweep
