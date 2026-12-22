import OrdersSelectedCosts

/-! Cofinal calibrated families, with room to impose any eventual test on the index. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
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

    {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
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

variable (Sys : WindowPrice.System E) (hSys : LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    {U H₁ δ : ℝ}
    (hU : P.Mature W R ⌊U⌋₊) (hH : 0 ≤ H₁)
    (hδ : 0 < δ)

omit [Profiles] [Nonempty P.Alphabet] in
include W in
theorem modulus_twice : ∃ d : ℕ, modulusBase S = d * 2 := by
  have he : 2 ∈ S := W.sub (support_sub s y (by
    by_contra h
    exact (by decide : ¬5 ≤ 2) (large_outside W.hy.positive Nat.prime_two h)))
  obtain ⟨d,hd⟩ := modulus_dvd he
  exact ⟨d,hd.trans (Nat.mul_comm 2 d)⟩

omit [Profiles] [Nonempty P.Alphabet] in
include W in
theorem regular_programs {B ε : ℝ} (S₀ : Setup E (modulusBase S) R.shape R.shape.height B ε) :
    ∀ᶠ l : ℕ in atTop, Nonempty (Program S₀ F.mesh (P.rotated R) (l^8) l) := by
  have alt : ∀ D : ℕ, (∃ x, D = x * 2) →
      ∀ S₀ : Setup E D R.shape R.shape.height B ε,
      ∀ᶠ l : ℕ in atTop, Nonempty (Program S₀ F.mesh (P.rotated R) (l^8) l) := by
    rintro _ ⟨d,rfl⟩ X
    exact programs X _ F.mesh_bounds F.mesh_apart
  exact alt _ (P.modulus_twice W) S₀

include hSys hd hU hH hδ in
theorem trial_packs :
    ∀ᶠ l : ℕ in atTop, ∃ T : P.TrialPack W R Sys U H₁ (l^8) l, Nonempty (T.Costs δ) := by
  obtain ⟨acc⟩ := P.accuracy R (half_pos hδ)
  obtain ⟨M⟩ := Archive.market E S F R.shape PrimeEstimate.result
  obtain ⟨B,S₀,hB⟩ := power_setup E (P.modulus_gt_one W) (le_refl R.shape.height)
    (half_pos acc.pos)
  have h₁ := power_limits E R.shape P.paletteSize acc.high (half_lt_self acc.pos)
  have h₂ := columns_late P.translated S₀ F.mesh (P.rotated R)
  filter_upwards [P.regular_programs W R S₀,
    levels.eventually (Auxiliary.pool_exists P.Full),
    levels.eventually h₁,levels.eventually (late (∑ v ∈ points E S, v.place.weight)),
    levels.eventually (late M.C),levels.eventually (Trial.prior_eventually (Fintype.card P.Full) hδ),
    levels.eventually (P.mature W R), levels.eventually (late U),
    levels.eventually S₀.prefix_eventually, late (2*H₁^2),levels.eventually h₂]
    with l ⟨V₁⟩ ⟨Y₀⟩ hl hs hC hG ht hu hr hh hb
  exact P.selected_costs W R Sys hSys hd hU hH hδ V₁ Y₀ acc M hB hl hs hC hG ht hu hr hh
    (hb l V₁ _ fun i => P.reserve_cases i _)

include hSys hd hU hH in
theorem trial_pack {Test : ℕ → Prop} (hTest : ∀ᶠ l : ℕ in atTop, Test l) (hδ : 0 < δ) :
    ∃ l : ℕ, Test l ∧ ∃ T : P.TrialPack W R Sys U H₁ (l^8) l, Nonempty (T.Costs δ) :=
  (hTest.and (P.trial_packs W R Sys hSys hd hU hH hδ)).exists

#print axioms trial_pack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
