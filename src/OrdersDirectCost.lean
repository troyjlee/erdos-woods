import OrdersDirectMatrix

/-! # Additivity of panel charges for a direct sum of tests -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Real Sweep Finset
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X Y Z : Type}
variable {b : Type} [Fintype b] {A : Env X} {E : Env Y} {F : Env Z}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u H N : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
variable {α R β γ ν χ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype R] [Fintype ν]
namespace Implementation
open Shadow

variable {U J : α → Type} {G : ∀ i, Env (U i)} {B : ∀ i, Env (J i)}
    {γ' ν' : Type} [Fintype γ'] [Fintype ν']
    (f : γ ⊕ γ' ≃ α) (r : ν ⊕ ν' ≃ R)
variable [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] {x : ∀ i, Raw K b (G i) q}
    (C : ∀ i, Implementation (x i)) (B₀ : α → Book Unit χ)
    (S : Schedule.Cells K s χ) (w : χ → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (m : ℕ) (u t H : ℝ)
    {M : Matrix R α (𝓞 K)} {W : Matrix ν γ (𝓞 K)} {W' : Matrix ν' γ' (𝓞 K)}
    {d : R → ℝ}
    (hs : M.submatrix r f = Matrix.fromBlocks W 0 0 W')

theorem sum_slate :
    slate C ((Book.join B₀).family S w he) m u t H =
      (slate (fun j => C (f (.inl j)))
        ((Book.join fun j => B₀ (f (.inl j))).family S w he) m u t H).pull
          (subLocal G (fun i => (C i).B) (fun i => f (.inl i))) +
      (slate (fun j => C (f (.inr j)))
        ((Book.join fun j => B₀ (f (.inr j))).family S w he) m u t H).pull
          (subLocal G (fun i => (C i).B) (fun i => f (.inr i))) := by
  erw [together_slate,together_sum f,together_slate,together_slate]

theorem sum_capacity :
    (Book.join B₀).capacity S b I t =
      (Book.join fun j => B₀ (f (.inl j))).capacity S b I t +
      (Book.join fun j => B₀ (f (.inr j))).capacity S b I t := by
  have h {γ : Type} [Fintype γ] (D : γ → Book Unit χ) :
      (Book.join D).length S = ∑ i,(D i).length S :=
    Book.collect_join D fun _ z => (S.band z).len
  simp only [Book.capacity,h]
  rw [←f.sum_comp,Fintype.sum_sum_type,mul_add,mul_add]

theorem sum_background (P : System K) :
    P.C.cost (base C (index_map G) H) =
      P.C.cost (base (fun j => C (f (.inl j))) (index_map _) H) +
      P.C.cost (base (fun j => C (f (.inr j))) (index_map _) H) := by
  simp only [isolated_base]
  erw [independent_cost C]
  rw [←f.sum_comp,Fintype.sum_sum_type]
  erw [independent_cost (fun j => C (f (.inl j))),independent_cost (fun j => C (f (.inr j)))]

include hs in
theorem sum_joint (P : System K) :
    P.C.cost (assay C (index_map G) ((Book.join B₀).family S w he)
      (Output.panel b M m u d) t H) =
      P.C.cost (assay (fun j => C (f (.inl j))) (index_map _)
        ((Book.join fun j => B₀ (f (.inl j))).family S w he)
        (Output.panel b W m u (fun i => d (r (.inl i)))) t H) +
      P.C.cost (assay (fun j => C (f (.inr j))) (index_map _)
        ((Book.join fun j => B₀ (f (.inr j))).family S w he)
        (Output.panel b W' m u (fun i => d (r (.inr i)))) t H) := by
  rw [slate_assay]
  erw [sum_slate f,sum_matrixBill f r C hs,add_add_add_comm,
    ←split_cost f (G:=G) (B:=fun i => (C i).B) P]
  apply congrArg _
  erw [slate_assay,slate_assay,←map_add,←map_add]
  rfl

include hs in
theorem sum_value (P : System K) :
    value C ((Book.join B₀).family S w he) (Output.panel b M m u d) P t H
      ((Book.join B₀).capacity S b I t) =
      value (fun j => C (f (.inl j)))
        ((Book.join fun j => B₀ (f (.inl j))).family S w he)
        (Output.panel b W m u (fun i => d (r (.inl i)))) P t H
          ((Book.join fun j => B₀ (f (.inl j))).capacity S b I t) +
      value (fun j => C (f (.inr j)))
        ((Book.join fun j => B₀ (f (.inr j))).family S w he)
        (Output.panel b W' m u (fun i => d (r (.inr i)))) P t H
          ((Book.join fun j => B₀ (f (.inr j))).capacity S b I t) := by
  simp only [value,charge,net]
  rw [sum_joint f r C B₀ S w he m u t H hs P,
    sum_background f C H P,sum_capacity f]
  ring

#print axioms sum_value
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

variable {γ ν γ' ν' : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype ν']
    (f : γ ⊕ γ' ≃ α) (r : ν ⊕ ν' ≃ R)
    {M₀ : Matrix R α (𝓞 K)} {W : Matrix ν γ (𝓞 K)} {W' : Matrix ν' γ' (𝓞 K)}
    {d₁ : R → ℝ}

theorem press_sum (hs : M₀.submatrix r f = Matrix.fromBlocks W 0 0 W') :
    V.press β A₀ x p hh Z P t N u ℓ M₀ d₁ =
      V.press β A₀ (fun j => x (f (.inl j))) (fun j => p (f (.inl j)))
        hh Z P t N u ℓ W (fun i => d₁ (r (.inl i))) +
      V.press β A₀ (fun j => x (f (.inr j))) (fun j => p (f (.inr j)))
        hh Z P t N u ℓ W' (fun i => d₁ (r (.inr i))) := by
  unfold press price Method.fleet Method.amount
  exact sum_value f r _ _ _ _ _ _ _ _ _ hs P

#print axioms press_sum
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
