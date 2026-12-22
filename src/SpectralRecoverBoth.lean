import SpectralCompletedPrice

/-!
# Recover the reverse and mixed costs from their completed matrices
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {I : Sector} {R : Type} [Fintype R]
  {α m : Type} [Fintype α] [Fintype m]
  {U : Type} [Fintype U] [Nonempty U] {E : Env U}
  {xa : α → m → R → U → 𝓞 K} {V₀ : Reading L.series E}
  {d : α → ℝ} {h : R → ℝ} {H t : ℝ} {Y₀ : Test K E}
  (hx : ∀ a k i, E.Typed I (xa a k i))

variable {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {Y₁ : Test K A₀}
  {ya : α → m → R → X → 𝓞 K}
  (hy : ∀ a k i, A₀.Typed I (ya a k i))
  (M N : Matrix R R (𝓞 K))


variable (e : R ⊕ R ≃ R ⊕ R)

open ErdosWoods.Comparison.Orders.Metric
variable [LinearOrder R] (d : α → ℝ)
   (P : System K) (Y₀ : Test K E) (Y₁ : Test K A₀)

omit [LinearOrder R] [NumberField K] [Fintype R] [Fintype α] [Fintype m]
  [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
include hx hy in
theorem both_typed (a : α) (k : m) (i : R) :
    (E.prod A₀).Typed I ((fromLeft X (xa a k) + fromRight U (ya a k)) i) := by
  have he : (E.prod A₀).Typed I (fromLeft X (xa a k) i) := (hx a k i).comp Env.local_fst
  have hf : (E.prod A₀).Typed I (fromRight U (ya a k) i) := (hy a k i).comp Env.local_snd
  intro x y hxy
  simp only [Pi.add_apply,he hxy,hf hxy]

def mixedTest (Y₀ : Test K E) (Y₁ : Test K A₀) (d : α → ℝ) (h : R → ℝ) :=
  separate Y₀ Y₁ + posts (fun a k => applyRows_typed (both_typed hx hy a k) M) d h

theorem recover_mixed (hm : M.det = 1) (hh : ∀ i, 0 ≤ h i) :
    P.C.cost (outbound (join_typed hx hy (Equiv.refl _)) (Mixed.extend M)
      (separate Y₀ Y₁) d (Mixed.depth h)) =
      P.C.cost (mixedTest hx hy M (primeTest hx Y₀ d) (primeTest hy Y₁ d) d h) := by
  have hl : ∀ a k i, (E.prod A₀).Typed I (fromRight U (ya a k) i) :=
    fun a k i => (hy a k i).comp Env.local_snd
  refine completed_price hx hy (Equiv.refl _) d P Y₀ Y₁
    (fun a k => applyRows_typed (both_typed hx hy a k) M) hl _
    (by rw [Mixed.determinant M hm];exact one_ne_zero) (fun a k => mixed_rows _ _ _) hh ?_
  rw [posts_pull hy hl Env.local_snd (fun _ _ _ => rfl),separate,primeTest,primeTest,
    map_add,map_add]
  exact le_trans le_add_self le_add_self

theorem recover_reverse (hh : ∀ i, h i ≤ H) :
    P.C.cost (outbound (join_typed hx hy (Equiv.sumComm R R)) (Paired.extend (N*M))
      (separate Y₀ Y₁) d (Paired.depth h H)) =
      P.C.cost (reverseTest hx hy M N (primeTest hx Y₀ d) (primeTest hy Y₁ d) d h H) := by
  have hl : ∀ a k i, (E.prod A₀).Typed I (fromLeft X (xa a k) i) :=
    fun a k i => (hx a k i).comp Env.local_fst
  refine completed_price hx hy (Equiv.sumComm R R) d P Y₀ Y₁
    (turn_typed hx hy M N) hl _ (by rw [Paired.determinant];exact one_ne_zero)
    (fun a k => ?_) (fun i => sub_nonneg.mpr (hh i)) ?_
  · rw [show joinRows (Equiv.sumComm R R) xa ya a k =
        Sum.elim (fromRight U (ya a k)) (fromLeft X (xa a k)) from by
          funext i;cases i <;> rfl]
    exact reverse_rows _ _ _ _
  rw [posts_pull hx hl Env.local_fst (fun _ _ _ => rfl),separate,primeTest,primeTest,
    map_add,map_add]
  exact le_trans le_add_self le_self_add

#print axioms recover_reverse
#print axioms recover_mixed

end ErdosWoods.Comparison.Orders.Tree.Polar
