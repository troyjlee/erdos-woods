import SpectralReadyAt

/-!
# The local parameters can be chosen before the split
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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

variable {S : Finset ℕ} {w : ℕ} {ε : ℝ}
local notation "q₀" => Row.ratio y j

theorem ready_at (hy : Row.Ready y s.cut) (hm : 0 < m) (hf : F.Follows (V.trace F) L H N f)
    (h : F.Enough (V.trace F)) (hr : P.room ε) :
    ∀ᶠ B : Finset ℕ in atTop, ∃ w, Nonempty (P.ReadyAt (B.filter Nat.Prime) w L H N f ε) := by
  obtain ⟨Z₀⟩ := P.rigged P.packetLog
  obtain ⟨a,ha,hc⟩ := P.clear_all Z₀
  obtain ⟨H₀,hi,hl,hw⟩ := P.common_order
  filter_upwards [P.covered_correction Z₀ H₀,eventually_ge_atTop (Prices.primes s y)]
    with B he hb
  let S := B.filter Nat.Prime
  have hs : relevant s y ⊆ S := fun p hp =>
    mem_filter.mpr ⟨hb (Prices.subset s y hp),Prices.prime s y p (Prices.subset s y hp)⟩
  have hs' : ∀ᶠ W : ℝ in atTop, ∀ i, P.savedDepth zero_le_one i + 1 ≤ W :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  have h₁ : ∀ᶠ W : ℝ in atTop, ∀ v ∈ points E S, ∀ i, 2 * P.bias v i ≤ W :=
    (points E S).eventually_all.mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨W,hW,hsv,hv,hses⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hs'.and (h₁.and (P.prepare_sessions (1*a) h hy S)))).exists
  obtain ⟨t₀,ht⟩ := Depths.choose (β:=Index P.plan.process.grade) W
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := ((hses t₀ ht).and ((P.secure t₀ S Z₀ H₀ hf hr hi hl he).and
    (Haar.tol_limit.eventually (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨w,⟨Z₀,H₀,W,t₀,a,ha,hc,hw,hw₁,hy,hm,hs,fun _ hp => (mem_filter.mp hp).2,
    h,hW,ht,?_,?_,hw₂⟩⟩
  · rw [P.same_gain]
    exact hsv
  · intro v hv' i
    have hu : 1 + Haar.tol w ≤ 2 := by linarith only [show Haar.tol w < 1 from hw₃]
    exact (mul_le_mul_of_nonneg_right hu (P.bias_nonneg _)).trans (hv v hv' i)

#print axioms ready_at


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
