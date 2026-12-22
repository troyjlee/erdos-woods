import OrdersGateMerge

/-!
# Finite bounds for integral multiplication tables

All constants are given in an integral basis. The price of a gate
depends on these constants logarithmically, independently of the
alphabets on its leaves.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}

open Real (exp log)
variable {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
variable {h ℓ R R₁ R₂ : ℝ} {m₀ : b → b → b → 𝓞 K}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}

def Short (β : Module.Basis d ℤ (𝓞 K)) (x : b → 𝓞 K) (R : ℝ) : Prop :=
  ∀ i j, |(β.equivFun (x i) j : ℝ)| ≤ exp R

def weight (β : Module.Basis d ℤ (𝓞 K)) (m₀ : b → b → b → 𝓞 K) (i : b) (k : d) :=
  ∑ z : b × b, ∑ p : d, ∑ q : d, |(β.equivFun (m₀ i z.1 z.2 * β p * β q) k : ℝ)|

def Growth (β : Module.Basis d ℤ (𝓞 K)) (m₀ : b → b → b → 𝓞 K) (h : ℝ) : Prop :=
  0 ≤ h ∧ ∀ i k, weight β m₀ i k ≤ exp h

omit [NumberField K] in
theorem growth_exists (β : Module.Basis d ℤ (𝓞 K)) (m₀ : b → b → b → 𝓞 K) :
    ∃ h, Growth β m₀ h := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun z : b × d => weight β m₀ z.1 z.2)).bddAbove
  refine ⟨max 0 r, le_max_left _ _, fun i k => ?_⟩
  calc
    _ ≤ r := hr ⟨(i,k),rfl⟩
    _ ≤ exp (max 0 r) := by linarith [le_max_right (0:ℝ) r, Real.add_one_le_exp (max 0 r)]

omit [NumberField K] in
theorem expand_mul (β : Module.Basis d ℤ (𝓞 K)) (x y z : 𝓞 K) (i : d) :
    (β.equivFun (z*x*y) i : ℝ) =
    ∑ p, ∑ q, (β.equivFun x p : ℝ) * β.equivFun y q *
      β.equivFun (z*β p*β q) i := by
  have e : z*x*y = ∑ p, ∑ q, (β.equivFun x p * β.equivFun y q) • (z*β p*β q) := by
    conv_lhs =>
      rw [←β.sum_repr x, ←β.sum_repr y]
    conv_lhs =>
      lhs
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_smul,mul_smul_comm,smul_mul_assoc]
    exact smul_comm _ _ _
  rw [e]
  simp only [map_sum, Finset.sum_apply, Int.cast_sum, map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

omit [NumberField K] [Finite X] [Nonempty X] in
theorem Growth.apply (hg : Growth β m₀ h)
    {x : Circuit K b A q₁} {y : Circuit K b A q₂} {z : X}
    (hx : Short β (fun i => x.out i z) R₁) (hy : Short β (fun i => y.out i z) R₂) :
    Short β (bilinear x y m₀ z) (R₁+R₂+h) := by
  intro i k
  calc
    _ ≤ exp R₁ * exp R₂ * weight β m₀ i k := by
      simp only [bilinear, weight, map_sum, Finset.sum_apply, Int.cast_sum,
        Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [expand_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hx _ _) (hy _ _) (abs_nonneg _) (Real.exp_pos R₁).le) (abs_nonneg _)
    _ ≤ _ := by
      rw [Real.exp_add,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hg.2 i k) (by positivity)

end Circuit
end ErdosWoods.Comparison.Orders.Tree
