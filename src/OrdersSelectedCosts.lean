import OrdersTrialCost
import OrdersLiveHistory
import OrdersProgramColumns
import OAI.NumberTheory.Beal.PrimeEstimate.Main

/-! Select the history tolerance, common event spacing and witness for a given late program. -/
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

variable {l : ℕ} {B ε : ℝ} {S₀ : Setup E (modulusBase S) R.shape R.shape.height B ε}
    (V₁ : Program S₀ F.mesh (P.rotated R) G l) (Y₀ : Auxiliary.Pool P.Full G)
    (acc : P.Accuracy R (δ/2)) (market : Market E S F R.shape)
    (hB : ModO.repConstant S₀.β + B = Residue.Family.margin S₀.β)
    (hl : PowerLimits E R.shape P.paletteSize G ε acc.ξ acc.high)
    (hs : (∑ v ∈ points E S, v.place.weight) ≤ G)
    (hC : market.C ≤ G)
    (hG : Fintype.card P.Full * (2/(G:ℝ)^70) ≤ δ)
    (ht : P.Mature W R G)
    (hu : U ≤ G)
    (hr : S₀.PrefixRoom G)
    (hh : 2*H₁^2 ≤ l)
    (hb : ∀ j, |column F.mesh (P.rotated R) P.translated
        (P.reserveFee (whole R.shape.height (modulusBase S) l)) j| ≤ Tuning.depth G)

local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)

omit [Profiles] [Nonempty P.Alphabet] in
theorem reserve_cases (x : P.Alphabet) (d : ℝ) :
    P.reserveFee d x = 0 ∨ P.reserveFee d x = d := by
  rcases x with ⟨_,_|_⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

include hSys hd hU hH hδ V₁ Y₀ hB hl hs hC hG ht hu hr hh hb
theorem selected_costs :
    ∃ T : P.TrialPack W R Sys U H₁ G l, Nonempty (T.Costs δ) := by
  have hc := P.live_uniform R V₁ H₁ (half_pos hδ)
  have hx := P.live_history R V₁ H₁ hδ
  have h' : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ ≤ 1 ∧
      ∀ D₁ : Config V₁.V P.translated π₀ H₁ (Tuning.depth G) G (G^2), ∀ i,
        θ * P.history R (D₁.elapsed i V₁.V S₀.β) ≤ δ :=
    (show ∀ᶠ θ in 𝓝[>] (0:ℝ), 0 < θ from self_mem_nhdsWithin).and
      ((show ∀ᶠ θ in 𝓝 (0:ℝ), θ ≤ 1 from ge_mem_nhds zero_lt_one).and hx |>.filter_mono nhdsWithin_le_nhds)
  obtain ⟨θ,hθ,hθ',hμ⟩ := h'.exists
  obtain ⟨m',hm,ha⟩ := market.offer (n:=G) (c:=G^2) (U:=(G:ℝ))
    PrimeEstimate.result V₁.V V₁.eps hθ
  have hp := V₁.pick Y₀ hr hb hH hh (fun i => P.reserve_cases i _)
  obtain ⟨g,hs₁,hₐ,hₚ⟩ := (hc.and (ha.and hp)).exists
  obtain ⟨Λ⟩ := V₁.tile.display g
  obtain ⟨i,D₁,a⟩ := hₚ Λ Sys
  have hm' : (1:ℝ) ≤ S₀.batch G := (one_le_pow₀ V₁.one).trans V₁.num
  let _ : Nonempty (Fin (S₀.batch G)) := ⟨⟨0,by exact_mod_cast hm'⟩⟩
  have con := P.contest W R V₁ i D₁ Λ market ht hU hu hθ hθ' hm (hₐ Λ i) a
  let T : P.TrialPack W R Sys U H₁ G l :=
    { B, ε, setup := S₀, prog := V₁, g, disp := Λ, pool := Y₀, i, config := D₁,
      picked := a, m', hm, θ, contest := con }
  exact ⟨T,T.costs hSys hd acc market hl hB (fun σ => hs₁ Λ σ D₁ i) (hμ D₁ i)
    hs (hₐ Λ i) hC hG⟩

#print axioms selected_costs
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
