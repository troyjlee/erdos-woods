import SpectralPortalReady
import SpectralTransfer

/-!
# A simultaneous choice of local credits, portal estimates and depths
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

structure ReadyAt (S : Finset ℕ) (w L H N : ℕ) (f : ℕ → ℝ) (ε : ℝ) where
  Z₀ : P.Rigged P.packetLog
  H₀ : ℕ
  W : ℝ
  t₀ : Index P.plan.process.grade → ℝ
  a : 𝓞 E
  ha : a ≠ 0
  hc : ∀ x, Nonempty ((P.augmented Z₀ x).Integral 1 a Z₀.Y)
  hw : ∀ x i, P.loadAt x i ≤ H₀
  hs : ∀ v ∈ points E S, ∀ Ω ∈ (F.refineAt q₀ v w).parts,
    Nonempty (P.Session v (r.paired v) Ω (zero_le_one.trans (tol_scale w)) t₀ (1*a))
  hy : Row.Ready y s.cut
  hm : 0 < m
  sub : relevant s y ⊆ S
  pr : ∀ p ∈ S, Nat.Prime p
  h : F.Enough (V.trace F)
  pos : 1 ≤ W
  depths : Depths W t₀
  saved : ∀ i, P.savedDepth (zero_le_one.trans (tol_scale w)) i + 1 ≤ W
  bias : ∀ v ∈ points E S, ∀ i, (1 + Haar.tol w) * P.bias v i ≤ W
  secured : P.Secured t₀ S Z₀ H₀ w L H N f ε

theorem same_gain {u : ℝ} (hu : 0 ≤ u) : P.savedDepth hu = P.savedDepth zero_le_one := by
  funext i
  change Option P.plan.Out at i
  cases i <;> rfl

theorem common_order :
    ∃ H₀ : ℕ, (∀ x i, P.plan.input x i ≤ H₀) ∧
      (∀ x i, (V.schedule r F).list m m x i ≤ H₀) ∧ (∀ x i, P.loadAt x i ≤ H₀) := by
  have h (X I : Type) [Finite X] [Finite I] (u : X → I → ℕ) :
      ∀ᶠ n : ℕ in atTop, ∀ x i, u x i ≤ n :=
    eventually_all.mpr fun x => eventually_all.mpr fun i => eventually_ge_atTop _
  exact ((h _ _ P.plan.input).and
    ((h _ _ ((V.schedule r F).list m m)).and (h _ _ P.loadAt))).exists

namespace ReadyAt
variable {P} (T : P.ReadyAt S w L H N f ε)

theorem hn (i) : 0 ≤ T.t₀ i := zero_le_one.trans (T.pos.trans (T.depths.floor i))

theorem gap : ∀ j, ∀ i < j, T.t₀ j + 1 ≤ T.t₀ i := fun _ _ hij =>
  (add_le_add le_rfl T.pos).trans (T.depths.separated T.pos hij)

end ReadyAt

#print axioms common_order


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
