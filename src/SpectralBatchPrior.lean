import SpectralPacketBatch

/-!
# Separate the fixed background and locate the initial markers and taps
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

theorem fixed_taps : (B.fixed T).Taps := by
  rw [fixed,Test.Taps,Test.all_add]
  exact ⟨base_taps _ _ _,base_taps _ _ _⟩

theorem prior_pure : (B.prior T ℓ).Pure := by
  rw [prior,Test.Pure,Test.all_add]
  exact ⟨slate_pure _ _ _ _ _ _,(base_taps _ _ _).pure⟩

theorem prior_eq :
    B.prior T ℓ = marks B.rawSignal (B.marksAt T) T.markerDepth +
      (∑ i, (B.circuits i).frontTap ℓ T.prefixDepth) + B.fixed T := by
  unfold prior slate fixed
  rw [add_assoc]
  rfl

theorem retain_markers :
    marks B.rawSignal (B.marksAt T) T.markerDepth ≤ B.prior T ℓ :=
  (slate_marks B.impl (B.marksAt T) ℓ T.prefixDepth T.markerDepth T.backgroundDepth).trans le_self_add

theorem retain_background (i : Ω) :
    (B.circuits i).background T.markerDepth ≤ B.prior T ℓ :=
  (retain_bg B.impl (index_map fun i => (B.src i).env) _ i).trans le_add_self

theorem front [NeZero ℓ] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (k : m) (i : Ω) :
    see L.series B.env T.prefixDepth (fun x => modO ℓ (B.waves k x i)) ≤ (B.prior T ℓ).read L := by
  rw [prior,Test.read_add]
  exact le_sup_of_le_left (slate_front _ _ _ _ _ _ L k i)

theorem can_swap (k : m) : Swaps (B.waves k) :=
  swaps B.impl k

theorem uses (i : Ω) : (B.rawSignal i).Uses (B.impl i).matrix (B.circuits i) :=
  combines _ _ _

#print axioms front
#print axioms prior_eq

end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
