import OrdersGroupCost

/-! # Level comparison on all identity slices simultaneously -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount

open Implementation Shadow ProbeCalculus
variable {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K)) (A₀ : Method β m s)
    {R : Type} [Fintype R] (x : α → Source K m dir)
    (p : α → Track n c k) (hh : 0 ≤ ε)
    (Z : V.Display n c H g) (P : System K)
    (t N u : ℝ) (ℓ : ℕ)

open Filter
variable {γ ν γ' : Type} [Fintype γ] [Fintype γ'] [Fintype ν]
    (f : γ' × γ ≃ α) (r : γ' × ν ≃ R)
    {M₀ : Matrix R α (𝓞 K)} {B : γ' → Matrix ν γ (𝓞 K)}
    {d₁ : R → ℝ} {ρ : ℝ}

theorem press_split (hs : Split f r M₀ B) :
    V.press β A₀ x p hh Z P t N u ℓ M₀ d₁ =
      ∑ z, V.press β A₀ (fun j => x (f (z,j))) (fun j => p (f (z,j)))
        hh Z P t N u ℓ (B z) (fun i => d₁ (r (z,i))) := by
  unfold press price Method.fleet Method.amount
  exact section_value f r _ _ _ _ _ _ _ _ _ hs P

variable {t N u}
theorem press_level [IsGalois ℚ K]
    (J : γ' → Track n c k) (hJ : ∀ z, (J z).legal)
    (hp : ∀ z j, ∀ x ∈ p (f (z,j)), ∀ y ∈ J z, x.1 < y.1)
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (h₀ : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hN : t ≤ N) (hρ : 0 < ρ) :
    ∀ᶠ g : ℝ in atTop, ∀ {H : ℝ} (Z : V.Display n c H g)
      {M₀ : Matrix R α (𝓞 K)} {B : γ' → Matrix ν γ (𝓞 K)},
      Split f r M₀ B → ∀ {d₁ : R → ℝ} (_ : ∀ i, d₁ i ≤ u) {ℓ : ℕ}
      (_ : ∃ i, ℓ ∣ D^i) (P : System K),
      V.press β A₀ x p hh Z P t N u ℓ M₀ d₁ ≤
        V.press β A₀ x (fun i => p i ++ J (f.symm i).1) hh Z P t N u ℓ M₀ d₁ +
        ∑ z, (A₀.debit N (V.path β (J z)) (V.sources β (fun i => x (f (z,i)))
          (fun i => p (f (z,i)))) + ρ) := by
  filter_upwards [eventually_all.mpr fun z => V.level_comparison β A₀
    (fun i => x (f (z,i))) (fun i => p (f (z,i))) hh (J z) (hJ z) (hp z)
    hd hw h₀ ht hN hρ] with g hg
  intro H Z M₀ B hs d₁ hd₁ ℓ hℓ P
  rw [press_split V β A₀ _ _ _ _ _ _ _ _ _ f r hs,
    press_split V β A₀ _ _ _ _ _ _ _ _ _ f r hs,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  simp only [f.symm_apply_apply]
  rw [←add_assoc]
  exact hg z Z (Output.panel m (B z) ℓ u (fun i => d₁ (r (z,i))))
    (Output.panel_legal hℓ (fun i => hd₁ _)) P

#print axioms press_level
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
