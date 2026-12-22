import SpectralBatchComponents

/-!
# The two original machines and their sum in the selected comparison
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {M : Mesh ι} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m]

open Polar
open Filtration (Column)
variable {R χ : Type} [Fintype R] [DecidableEq R] {κ : ℝ} {v : FinPlace K}
   {L : ScaledModel v κ} {W : World L.series} {cut : Cut}

variable {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
    [DecidableEq (γ ⊕ Column N)]
    (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)
    (t₀ : β → ℝ) (u : ℝ)
    (X Z : PacketBatch K m dir χ (slices p α × (γ ⊕ Column N)))
    (T : PanelTime K s χ) (z : ℝ) (ℓ : ℕ)
    {U : Type} [Fintype U] [Nonempty U] {E : Env U}
    {f : U → X.Space} (hf : E.Local X.env f)

def projectedMachine : Machine K E (slices p α × m) γ N :=
  machine (fun a k i => (D.signal_typed p X.typed a k i).comp hf) σ Y (D.initial p z) t₀ u ℓ
    T.prefixDepth (fixed_pull p X T ℓ hf) (marker_pull p X T hf)

def leftMachine : Machine K (X.env.prod Z.env) (slices p α × m) γ N :=
  D.projectedMachine p σ Y t₀ u X T z ℓ Env.local_fst

def rightMachine : Machine K (X.env.prod Z.env) (slices p α × m) γ N :=
  D.projectedMachine p σ Y t₀ u Z T z ℓ Env.local_snd

def sumMachine : Machine K (X.env.prod Z.env) (slices p α × m) γ N :=
  machine (both_typed (D.signal_typed p X.typed) (D.signal_typed p Z.typed)) σ Y
    (D.initial p z) t₀ u ℓ T.prefixDepth
    (show (0 : Test K (X.env.prod Z.env)).Taps by simp [Test.Taps])
    (show (0 : Test K (X.env.prod Z.env)).Pure by simp [Test.Pure])

variable (W₀ : System K)
    [DecidableEq γ] [DecidableEq β]

theorem projected_readings :
    Projects (D.signal_typed p X.typed) σ Y (D.initial p z) t₀ u hf (X.prior T ℓ) W₀
      (D.projectedMachine p σ Y t₀ u X T z ℓ hf) := by
  unfold projectedMachine
  refine projects (D.signal_typed p X.typed) σ Y (D.initial p z) t₀ u ℓ T.prefixDepth W₀ hf
    (X.prior T ℓ) (fun a k i => (D.signal_typed p X.typed a k i).comp hf) (fun _ _ _ => rfl)
    (fixed_pull p X T ℓ hf) (marker_pull p X T hf) ?_ ?_
  · exact D.retained p (fun a k i => (D.signal_typed p X.typed a k i).comp hf) σ Y
      (D.initial p z) t₀ u (fixed_pull p X T ℓ hf)
      (marker_pull p X T hf) X hf (fun _ _ _ _ => rfl) T ℓ (components p X T ℓ hf)
  · exact fun L => congrArg (Test.read L) (components p X T ℓ hf)

theorem projected_extension (e : ℕ) (L : ScaledModel v κ) :
    let H₀ := D.projectedMachine p σ Y t₀ u X T z ℓ hf
    ((D.prime p X T z (ℓ*e)).pull hf).read L ≤
      (basal H₀ + priorTest H₀ + tuple H₀ (ℓ*e) T.prefixDepth).read L := by
  intro H₀
  rw [add_assoc,Test.read_add,prime,primeTest,map_add,Test.read_add]
  apply sup_le
  · apply le_sup_of_le_right
    exact D.expanded p (fun a k i => (D.signal_typed p X.typed a k i).comp hf) σ Y
      (D.initial p z) t₀ u (fixed_pull p X T ℓ hf) (marker_pull p X T hf)
      X hf (fun _ _ _ _ => rfl) T ℓ (components p X T ℓ hf) L e
  · apply le_sup_of_le_left
    rw [←posts_pull (D.signal_typed p X.typed)
      (fun a k i => (D.signal_typed p X.typed a k i).comp hf) hf (fun _ _ _ => rfl)]
    exact (basal_read _ σ Y (D.initial p z) t₀ u ℓ T.prefixDepth
      (fixed_pull p X T ℓ hf) (marker_pull p X T hf) L).symm.le

#print axioms projected_readings
#print axioms projected_extension

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
