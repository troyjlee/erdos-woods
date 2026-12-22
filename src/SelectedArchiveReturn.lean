import SelectedArchiveBounty

/-! # A candidate-independent lower bound for the weighted award -/
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)


open Tree.Tiling Tree.Tiling.Palette Tree.Tiling.Palette.Instructions
open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice
open Tree.Schedule Sweep Sweep.Bands
variable {p₀ : Nat.Primes} {D' B e : ℝ} {n₀ c : ℕ}
    (D : Instructions F.mesh (P.rotated R) p₀ P.translated (P.reserveFee D') e B n₀ c)
    (i : Fin n₀) (b₁ : Fin c)
    {q : ℕ} {δ : ℝ} (V₀ : Palette q F.mesh (P.rotated R) δ)
    {d₀ : Type} [Fintype d₀] (β₀ : Module.Basis d₀ ℤ (𝓞 E))
    {η : ℝ} {I : Sector} {dir : Direction η R.shape I}
    {m₀ : Type} [Fintype m₀] [Nonempty m₀]
    (A₀ : Method β₀ m₀ R.shape) (x : (Fin n₀ → P.Alphabet) → Source E m₀ dir)
    {ε U g : ℝ} (hh : 0 ≤ ε)
    (Λ : V₀.Display n₀ c U g)
    (σ : Gal(E/ℚ)) {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
    (t₀ : Index P.plan.process.grade → ℝ) (t₁ N₁ u₁ u₂ z : ℝ) (ℓ : ℕ)

open scoped BigOperators
variable {m' : ℕ} (hm : 0 < m') {θ : ℝ}

theorem leafContact_nonneg (j : P.plan.In) : 0 ≤ P.leafContact R j := by
  refine sum_nonneg fun l _ => div_nonneg ?_ (Active.scale_pos _).le
  simp only [frequencyProfile,finitePair,Haar.Division.estimate]
  refine sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le
    (sum_nonneg fun J _ => mul_nonneg J.width_pos.le ?_)
  refine div_nonneg (List.sum_nonneg ?_) (by norm_num)
  intro z hz
  rcases List.mem_map.mp hz with ⟨u,_,rfl⟩
  exact (Q v).w_nonneg _ _

theorem award_history (ht : 0 ≤ θ) :
    (1-θ) * P.history R (D.elapsed i V₀ β₀) + log ℓ * P.inputMass ≤
      P.awardTarget R D i V₀ β₀ ℓ θ := by
  unfold history awardTarget
  have h := mul_nonneg ht (sum_nonneg (s:=univ) fun j _ => P.leafContact_nonneg R j)
  linarith only [h]

#print axioms award_history
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
