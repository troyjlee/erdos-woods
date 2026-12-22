import OrdersTrialPack
import SpectralPickedExtension

/-! # The average cost of extending the reserve archive -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

variable {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}

open Tree.Tiling Tree.Tiling.Palette Tree.Polar
open Cone WindowPrice Tree.Schedule Sweep Sweep.Bands
open Tree.Tuning Tree.Tuning.Program Polar Cascade
open scoped BigOperators
variable [Profiles] [Nonempty P.Alphabet]
namespace TrialPack
attribute [local instance] batch Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {P W R} {Sys : WindowPrice.System E} {U H₁ : ℝ} {l : ℕ}
    (T : P.TrialPack W R Sys U H₁ G l)
local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)
local notation "μ₀" => Selection.measure T.i (Fin (T.setup.batch G)) T.prog.I P.Alphabet

def added (σ : Gal(E/ℚ)) (b₁ : Fin (G^2)) (j : Fin (G^40)) :=
  let C := T.config
  let X := C.batch T.i b₁ T.prog.V T.setup.β T.prog.method (T.prog.sources π₀) (P.mainLetter σ)
  let Z := C.batch T.i b₁ T.prog.V T.setup.β T.prog.method (T.prog.sources π₀) (P.reserveLetter σ)
  let p := T.i
  let ℓ := positions (modulusBase S) G j
  let M := C.leftMachine p σ W.Z₀.Y W.t₀ U X Z (T.prog.timing T.disp) (Tuning.depth G) ℓ
  let R₁ := C.rightMachine p σ W.Z₀.Y W.t₀ U X Z (T.prog.timing T.disp) (Tuning.depth G) ℓ
  extending R₁ Sys (Tuning.extension (modulusBase S) G) (∑ o, quotientCost M (Tuning.extension (modulusBase S) G) o)

omit [Nonempty P.Alphabet] in
theorem growth_added (σ : Gal(E/ℚ)) (b₁ : Fin (G^2)) (j : Fin (G^40)) :
    (T.run (σ,b₁,j)).reserve.growth Sys.C = weightCount E S * T.added σ b₁ j := by
  rw [weightCount,sum_mul]
  rfl


theorem added_le (σ : Gal(E/ℚ)) (b₁ : Fin (G^2)) :
    (𝔼 j, T.added σ b₁ j) ≤ Program.reserve E P.Alphabet G l * μ₀ := by
  have hr : Function.Injective (P.reserveLetter σ) := by
    intro i k h
    simpa only [reserveLetter,Prod.mk.injEq,Sum.inr.injEq,true_and] using h
  have hh := T.picked.extend (P.reserveLetter σ) b₁ hr
  have he : 0 < modulusBase S := modulus_positive W.pr
  have : NeZero (Tuning.extension (modulusBase S) G) := ⟨(pow_pos he _).ne'⟩
  refine le_trans (expect_le_expect ?_) (le_trans hh (le_of_eq ?_))
  · intro j _
    have he := T.config.extension_le T.i σ W.Z₀.Y W.t₀ U
      (T.config.batch T.i b₁ T.prog.V T.setup.β T.prog.method (T.prog.sources π₀)
        (P.mainLetter σ))
      (T.config.batch T.i b₁ T.prog.V T.setup.β T.prog.method (T.prog.sources π₀)
        (P.reserveLetter σ))
      (T.prog.timing T.disp) (Tuning.depth G) (positions (modulusBase S) G j)
      Sys (Tuning.extension (modulusBase S) G)
    simpa only [Fintype.card_fin] using! he
  · rw [Selection.measure,Fintype.card_fin]
    ring

#print axioms growth_added
#print axioms added_le
end TrialPack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
