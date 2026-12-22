import OrdersTensorAccurate

/-! # Convexity of fixed-matrix prices in all depths -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}

variable {A C : Type} [Fintype A] [Fintype C]
namespace Bands
variable {B : Bands v.resPrime A} {V : C → Type}
variable [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]
variable {red : ∀ i, 𝓞 K →+ V i}
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}

open Real
variable {H D₀ q : ℝ}
variable {Y R Z : Type} [Fintype Y] [Fintype R] [Fintype Z]
variable {D : R → Emb K → ℝ} {y : Z → X → Y → 𝓞 K}
variable {w : Y → ℝ} {M : Matrix R Y (𝓞 K)} {p : R → Finset R}
variable {d d' : R → ℝ} {idx : R → ℕ}

variable {P₀ : R → Finset R} {x : X → Y → 𝓞 K}
variable {source : A → Gal(K/ℚ) → Y → ℕ}
variable {target : A → Gal(K/ℚ) → R → ℕ}

open Discount WindowPrice
variable {S : Test K E}



theorem bill_mix [Profiles] (P : System K) (hr : ∀ k a, E.Typed I (fun x => y k x a))
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    P.C.cost (S + matrixBill M y hr (fun i => (1-u)*d i + u*d' i)) ≤
      (1-u)*P.C.cost (S + matrixBill M y hr d) +
        u*P.C.cost (S + matrixBill M y hr d') := by
  exact P.C_mix (sub_nonneg.mpr hu.2) hu.1
    ((Test.Mix.refl S u).add (.sum fun i _ => .sum fun k _ => .run le_rfl))

end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Real Sweep
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u H N : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
variable {α R μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν] [Fintype R]
variable {M : Matrix R α (𝓞 K)}
    {m D : ℕ} {d : R → ℝ}

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q}
    (C : ∀ i, Implementation (x i))
    (B : μ → Mark K α s) (P : System K)
    (m : ℕ) (u t H a : ℝ)

variable [Profiles]

theorem panel_mix (M : Matrix R α (𝓞 K)) {d e : R → ℝ} {w : ℝ}
    (hw : w ∈ Set.Icc (0:ℝ) 1) :
    value C B (Output.panel b M m u (fun i => (1-w)*d i + w*e i)) P t H a ≤
    (1-w) * value C B (Output.panel b M m u d) P t H a +
      w * value C B (Output.panel b M m u e) P t H a := by
  let _ := Fintype.ofFinite (((i : α) → U i) × (∀ i, (C i).D))
  rw [slate_value,slate_value,slate_value]
  refine (sub_le_sub (sub_le_sub (Bands.bill_mix P _ hw) le_rfl) le_rfl).trans_eq ?_
  ring

end Implementation
end ErdosWoods.Comparison.Orders.Tree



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


theorem press_mix [Profiles] (W : Matrix R α (𝓞 K))
    {d₁ d₂ : R → ℝ} {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    V.press β A₀ x p hh Z P t N u ℓ W (fun i => (1-v)*d₁ i + v*d₂ i) ≤
    (1-v) * V.press β A₀ x p hh Z P t N u ℓ W d₁ +
    v * V.press β A₀ x p hh Z P t N u ℓ W d₂ := by
  unfold press price Method.fleet Method.amount
  exact panel_mix _ _ _ _ _ _ _ _ _ hv

#print axioms press_mix
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
