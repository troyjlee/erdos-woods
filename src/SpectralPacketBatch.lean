import SpectralInputSignals
import OrdersTensorPress

/-!
# The source, implementation and marks for a restricted block of letters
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

structure PanelTime (K : Type) [Field K] [NumberField K] (s : Shape) (χ : Type) where
  cells : Cells K s χ
  time : χ → ℝ
  slack : ℝ
  nonneg : 0 ≤ slack
  prefixDepth : ℝ
  markerDepth : ℝ
  backgroundDepth : ℝ

structure PacketBatch (K m : Type) [Field K] [NumberField K] [Fintype m]
    (q : Direction η s I) (χ Ω : Type) where
  src : Ω → Source K m q
  impl : ∀ i, Implementation (src i).signal
  book : Ω → Book Unit χ

namespace PacketBatch
open Implementation Shadow Sweep Sweep.Bands
variable (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (ℓ : ℕ)

abbrev Space := ((i : Ω) → (B.src i).X) × ((i : Ω) → (B.impl i).D)

instance : Fintype B.Space := Fintype.ofFinite _

abbrev env : Env B.Space := (Env.pi fun i => (B.src i).env).prod (shadow B.impl)

def rawSignal := raw B.impl (index_map fun i => (B.src i).env)
def circuits := combined B.impl (index_map fun i => (B.src i).env)

def waves : m → B.Space → Ω → 𝓞 K := Output.waves B.circuits

theorem typed (k : m) (i : Ω) : B.env.Typed I (fun x => B.waves k x i) :=
  (B.circuits i).typed k

def background (t : ℝ) : Test K B.env :=
  base B.impl (index_map fun i => (B.src i).env) t

def marksAt := (Book.join B.book).family T.cells T.time T.nonneg

def capacity := (Book.join B.book).capacity T.cells m I T.markerDepth

def prior : Test K B.env :=
  slate B.impl (B.marksAt T) ℓ T.prefixDepth T.markerDepth T.backgroundDepth +
    B.background T.markerDepth

def fixed : Test K B.env := B.background T.backgroundDepth + B.background T.markerDepth

def assayAt (W : Matrix R Ω (𝓞 K)) (d : R → ℝ) : Test K B.env :=
  B.prior T ℓ + matrixBill W B.waves B.typed d

def press (P : System K) (W : Matrix R Ω (𝓞 K)) (d : R → ℝ) :=
  value B.impl (B.marksAt T) (Output.panel m W ℓ T.prefixDepth d)
    P T.markerDepth T.backgroundDepth (B.capacity T)

theorem press_eq [Profiles] (P : System K) (W : Matrix R Ω (𝓞 K)) (d : R → ℝ)
    (ht : T.markerDepth ≤ T.backgroundDepth) :
    B.press T ℓ P W d =
      P.C.cost (B.assayAt T ℓ W d) - P.C.cost (B.background T.backgroundDepth) - B.capacity T :=
  extended_value _ _ _ _ _ _ _ _ ht W d

#print axioms press_eq

end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
