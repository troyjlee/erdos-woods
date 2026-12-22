import SpectralStageCap

/-!
# A single price bound for every refinement of a fixed local experiment
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

local notation "main₀" => Index.main P.plan.process.grade
local notation "scalar₀" => Index.scalar P.plan.process.grade
local notation "x₀" => (sample Ω:ℝ)
local notation "q₀" => Row.ratio y j
variable (hΩ : (sample Ω:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) (h : F.Enough (V.trace F))

variable {W : ℝ} {x x' : ℝ}

theorem same_cap (he : F.hits v.resPrime x = F.hits v.resPrime x')
    (i : Index P.plan.process.grade) :
    P.capAt v D c i x = P.capAt v D c i x' ∧ P.massAt v i x = P.massAt v i x' := by
  have hl (f : Weight F E) : enumerate v F f x = enumerate v F f x' := by
    rw [enumerate,enumerate,he]
  have hd (f : Weight F E) := r.peakDepth_eq v F D f he
  constructor
  · simp only [capAt,mainCap,traces,hl,hd]
  · rw [massAt,massAt,hl]

structure StageBudget (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (c : 𝓞 E) (W : ℝ) : Prop where
  pos : 1 ≤ W
  bias : ∀ i, 2 * P.bias v i ≤ W
  cap : ∀ x ∈ Haar.base v.resPrime, ∀ i, P.capAt v D c i x ≤ W ∧ P.massAt v i x ≤ W

theorem eventually_budget (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom) :
    ∀ᶠ W : ℝ in atTop, P.StageBudget v D c W := by
  let Y := F.refineAt q₀ v 0
  have hb : ∀ᶠ W : ℝ in atTop, ∀ i, 2 * P.bias v i ≤ W :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hc : ∀ᶠ W : ℝ in atTop, ∀ B ∈ Y.parts, ∀ i,
      P.capAt v D c i (sample B) ≤ W ∧ P.massAt v i (sample B) ≤ W :=
    Y.parts.eventually_all.mpr fun B _ => eventually_all.mpr fun i =>
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,hb,hc] with W hw h₁ h₂
  refine ⟨hw,h₁,?_⟩
  intro x hx i
  obtain ⟨B,hB,hx⟩ := Y.cover x hx
  have he := funext (F.hits_const (Y.clean _ hB) (F.refine_subset q₀ v 0)
    hx (Haar.sample_mem B))
  obtain ⟨ha,hb⟩ := P.same_cap (D:=D) c he i
  rw [ha,hb]
  exact h₂ B hB i

#print axioms eventually_budget


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
