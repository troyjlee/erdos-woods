import OrdersGroupPanel

/-! # Exact additivity of independent charges on matrix blocks -/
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
    (f : β × γ ≃ α) (r : β × ν ≃ R)
variable [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] {x : ∀ i, Raw K b (G i) q}
    (C : ∀ i, Implementation (x i)) (B₀ : α → Book Unit χ)
    (S : Schedule.Cells K s χ) (w : χ → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (m : ℕ) (u t H : ℝ)
    {M : Matrix R α (𝓞 K)} {W : β → Matrix ν γ (𝓞 K)}
    {d : R → ℝ}

theorem section_capacity :
    (Book.join B₀).capacity S b I t =
      ∑ z, (Book.join fun j => B₀ (f (z,j))).capacity S b I t := by
  have h (D : γ → Book Unit χ) :
      (Book.join D).length S = ∑ i,(D i).length S :=
    Book.collect_join D fun _ z => (S.band z).len
  have h' : (Book.join B₀).length S = ∑ i,(B₀ i).length S :=
    Book.collect_join B₀ fun _ z => (S.band z).len
  simp only [Book.capacity,h,h',Finset.mul_sum]
  rw [←f.sum_comp,Fintype.sum_prod_type]

theorem section_background (P : System K) :
    P.C.cost (base C (index_map G) H) =
      ∑ z, P.C.cost (base (fun j => C (f (z,j))) (index_map _) H) := by
  simp only [isolated_base]
  erw [independent_cost C]
  rw [←f.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  erw [independent_cost (fun j => C (f (z,j)))]

theorem section_joint (hs : Split f r M W) (P : System K) :
    P.C.cost (assay C (index_map G) ((Book.join B₀).family S w he)
      (Output.panel b M m u d) t H) =
      ∑ z, P.C.cost (assay (fun j => C (f (z,j))) (index_map _)
        ((Book.join fun j => B₀ (f (z,j))).family S w he)
        (Output.panel b (W z) m u (fun i => d (r (z,i)))) t H) := by
  rw [slate_assay]
  erw [section_slate f,section_matrixBill f r C hs,←sum_add_distrib,
    ←section_cost f (G:=G) (B:=fun i => (C i).B) P]
  apply congrArg _
  refine sum_congr rfl fun z _ => ?_
  erw [slate_assay,←map_add]
  rfl

theorem section_value (hs : Split f r M W) (P : System K) :
    value C ((Book.join B₀).family S w he) (Output.panel b M m u d) P t H
      ((Book.join B₀).capacity S b I t) =
      ∑ z, value (fun j => C (f (z,j)))
        ((Book.join fun j => B₀ (f (z,j))).family S w he)
        (Output.panel b (W z) m u (fun i => d (r (z,i)))) P t H
          ((Book.join fun j => B₀ (f (z,j))).capacity S b I t) := by
  simp only [value,charge,net,sum_sub_distrib]
  rw [section_joint f r C B₀ S w he m u t H hs P,
    section_background f C H P,section_capacity f]

#print axioms section_value
end Implementation
end ErdosWoods.Comparison.Orders.Tree
