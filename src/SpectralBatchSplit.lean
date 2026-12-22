import SpectralBatchPrior

/-!
# Independent environments of two blocks in the same program
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Schedule
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {η ε : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m]
  {χ Ω Γ R : Type} [Fintype Ω] [Fintype Γ] [Fintype R]

namespace PacketBatch
open Implementation Shadow Sweep Sweep.Bands
variable (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (ℓ : ℕ)

variable {Λ : Type} [Fintype Λ] (f : Γ ⊕ Λ ≃ Ω)

def pick (g : Γ → Ω) : PacketBatch K m q χ Γ where
  src i := B.src (g i)
  impl i := B.impl (g i)
  book i := B.book (g i)

def project (g : Γ → Ω) (x : B.Space) : (B.pick g).Space :=
  (fun i => x.1 (g i),fun i => x.2 (g i))

theorem local_project (g : Γ → Ω) : B.env.Local (B.pick g).env (B.project g) :=
  subLocal _ _ _

theorem project_waves (g : Γ → Ω) (x : B.Space) (k : m) (i : Γ) :
    (B.pick g).waves k (B.project g x) i = B.waves k x (g i) := by
  unfold waves circuits
  erw [Output.waves,Output.waves,combined,combined,Circuit.out_pull,Circuit.out_pull]
  rfl

def left := B.pick (fun i => f (.inl i))
def right := B.pick (fun i => f (.inr i))

def split : B.Space ≃ (B.left f).Space × (B.right f).Space :=
  splitMap f (fun i => (B.src i).X) (fun i => (B.impl i).D)

theorem split_iso : B.env.IsIso ((B.left f).env.prod (B.right f).env) (B.split f) :=
  splitIso f _ _

theorem background_split (t : ℝ) : B.background t =
    (Polar.separate ((B.left f).background t) ((B.right f).background t)).pull
      (B.split_iso f).local := by
  unfold background Polar.separate
  rw [map_add,testPull,testPull,isolated_base]
  erw [together_sum f,isolated_base,isolated_base]
  rfl

theorem prior_split : B.prior T ℓ =
    (Polar.separate ((B.left f).prior T ℓ) ((B.right f).prior T ℓ)).pull
      (B.split_iso f).local := by
  rw [prior,background_split (f:=f)]
  simp only [Polar.separate,prior,map_add,testPull,marksAt]
  erw [sum_slate f,add_add_add_comm]
  rfl

#print axioms prior_split

end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
