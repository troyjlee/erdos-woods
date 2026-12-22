import OrdersGroupEnv

/-! # Splitting the fixed slate and linear readings along identity factors -/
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

theorem isolated_front :
    ∑ i, (combined C (index_map G) i).frontTap m u =
      together (index_map G) (fun i => (C i).C.frontTap m u) := by
  simp only [together,Circuit.frontTap,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Test.tap,Test.pull_run,Cmd.pull,Tap.pull]
  congr 2
  apply Tap.ext
  · rfl
  · exact congrFun (Circuit.out_pull _ _) j
  · rfl

theorem together_slate :
    slate C ((Book.join B₀).family S w he) m u t H =
      together (index_map G) (fun i =>
        (source (C i)).solo ((B₀ i).family S w he) t + (C i).C.frontTap m u +
          (C i).C.background H) := by
  rw [slate,isolated,isolated_front,isolated_base]
  simp only [together,map_add,sum_add_distrib]
  rfl

theorem section_slate :
    slate C ((Book.join B₀).family S w he) m u t H =
      ∑ z, (slate (fun j => C (f (z,j)))
        ((Book.join fun j => B₀ (f (z,j))).family S w he) m u t H).pull
          (sectionAt f G (fun i => (C i).B) z) := by
  erw [together_slate,section_single f]
  refine sum_congr rfl fun z _ => ?_
  erw [together_slate]

def Split (f : β × γ ≃ α) (r : β × ν ≃ R)
    (M : Matrix R α (𝓞 K)) (W : β → Matrix ν γ (𝓞 K)) :=
  (∀ z i j, M (r (z,i)) (f (z,j)) = W z i j) ∧
    (∀ z z' i j, z' ≠ z → M (r (z,i)) (f (z',j)) = 0)

omit [Fintype R] [Fintype ν] in
theorem section_form (hs : Split f r M W) (z : β) (i : ν) (k : b) (p) :
    form M (Output.waves (combined C (index_map G)) k) (r (z,i)) p =
      form (W z)
        (Output.waves (combined (fun j => C (f (z,j))) (index_map fun j => G (f (z,j)))) k) i
        (fun j => p.1 (f (z,j)),fun j => p.2 (f (z,j))) := by
  simp only [form,Matrix.mulVec,dotProduct]
  rw [←f.sum_comp,Fintype.sum_prod_type,sum_eq_single_of_mem z (mem_univ _)]
  · refine sum_congr rfl fun j _ => ?_
    rw [hs.1]
    erw [Output.waves,Output.waves,combined,combined,Circuit.out_pull,Circuit.out_pull]
    rfl
  · exact fun z' _ hz' => sum_eq_zero fun j _ => by rw [hs.2 _ _ _ _ hz',zero_mul]

theorem section_matrixBill (hs : Split f r M W) :
    Bands.matrixBill M (Output.waves (combined C (index_map G)))
      (fun k j => (combined C (index_map G) j).typed k) d =
    ∑ z, (Bands.matrixBill (W z)
      (Output.waves (combined (fun j => C (f (z,j))) (index_map fun j => G (f (z,j)))))
      (fun k j => (combined (fun j => C (f (z,j)))
        (index_map fun j => G (f (z,j))) j).typed k) (fun i => d (r (z,i)))).pull
          (sectionAt f G (fun i => (C i).B) z) := by
  simp only [Bands.matrixBill]
  rw [←r.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  erw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Test.tap]
  congr 2
  apply Tap.ext
  · rfl
  · exact funext (section_form f r C hs z i k)
  · rfl

#print axioms section_matrixBill
end Implementation
end ErdosWoods.Comparison.Orders.Tree
