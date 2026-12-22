import OrdersDirectEnv

/-! # Rectangular block diagonal linear readings -/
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

include hs in
omit [Fintype ν] [Fintype ν'] [Fintype R] in
theorem form_inl (i : ν) (k : b) (p) :
    form M (Output.waves (combined C (index_map G)) k) (r (.inl i)) p =
      form W
        (Output.waves (combined (fun j => C (f (.inl j))) (index_map _)) k) i
        (fun j => p.1 (f (.inl j)),fun j => p.2 (f (.inl j))) := by
  have hm (j) : M (r (.inl i)) (f j) = (Matrix.fromBlocks W 0 0 W') (.inl i) j :=
    congrFun (congrFun hs (.inl i)) j
  simp only [form,Matrix.mulVec,dotProduct]
  rw [←f.sum_comp,Fintype.sum_sum_type]
  simp only [hm,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply,zero_mul,
    sum_const_zero,add_zero]
  refine sum_congr rfl fun j _ => ?_
  erw [Output.waves,Output.waves,combined,combined,Circuit.out_pull,Circuit.out_pull]
  rfl

include hs in
omit [Fintype ν] [Fintype ν'] [Fintype R] in
theorem form_inr (i : ν') (k : b) (p) :
    form M (Output.waves (combined C (index_map G)) k) (r (.inr i)) p =
      form W'
        (Output.waves (combined (fun j => C (f (.inr j))) (index_map _)) k) i
        (fun j => p.1 (f (.inr j)),fun j => p.2 (f (.inr j))) := by
  have hm (j) : M (r (.inr i)) (f j) = (Matrix.fromBlocks W 0 0 W') (.inr i) j :=
    congrFun (congrFun hs (.inr i)) j
  simp only [form,Matrix.mulVec,dotProduct]
  rw [←f.sum_comp,Fintype.sum_sum_type]
  simp only [hm,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,
    sum_const_zero,zero_add]
  refine sum_congr rfl fun j _ => ?_
  erw [Output.waves,Output.waves,combined,combined,Circuit.out_pull,Circuit.out_pull]
  rfl

include hs in
theorem sum_matrixBill :
    Bands.matrixBill M (Output.waves (combined C (index_map G)))
      (fun k j => (combined C (index_map G) j).typed k) d =
    (Bands.matrixBill W
      (Output.waves (combined (fun j => C (f (.inl j))) (index_map _)))
      (fun k j => (combined (fun j => C (f (.inl j)))
        (index_map _) j).typed k) (fun i => d (r (.inl i)))).pull
          (subLocal G (fun i => (C i).B) (fun i => f (.inl i))) +
    (Bands.matrixBill W'
      (Output.waves (combined (fun j => C (f (.inr j))) (index_map _)))
      (fun k j => (combined (fun j => C (f (.inr j)))
        (index_map _) j).typed k) (fun i => d (r (.inr i)))).pull
          (subLocal G (fun i => (C i).B) (fun i => f (.inr i))) := by
  simp only [Bands.matrixBill]
  rw [←r.sum_comp,Fintype.sum_sum_type]
  congr 1 <;> erw [map_sum] <;>
    refine sum_congr rfl fun i _ => ?_ <;>
    erw [map_sum] <;>
    refine sum_congr rfl fun k _ => ?_ <;>
    simp only [Test.tap] <;> congr 2 <;> apply Tap.ext
  · rfl
  · exact funext (form_inl f r C hs i k)
  · rfl
  · rfl
  · exact funext (form_inr f r C hs i k)
  · rfl

#print axioms sum_matrixBill
end Implementation
end ErdosWoods.Comparison.Orders.Tree
