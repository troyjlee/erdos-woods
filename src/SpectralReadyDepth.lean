import SpectralReadyAt
import SpectralGraphOrder

/-!
# The lower and shifted readings respect the same fixed order
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

open ErdosWoods.Comparison.Orders.Metric (prior rowOrder)
namespace ReadyAt
variable {P} (T : P.ReadyAt S w L H N f ε)
local notation "hu₀" => (le_trans zero_le_one (tol_scale w))
local notation "u₀" => (1 + Haar.tol w)

theorem base_order : Antitone T.t₀ := T.depths.antitone T.pos

theorem reduced_nonneg (i) : 0 ≤ (T.t₀ - P.savedDepth hu₀) i := by
  rw [Pi.sub_apply]
  linarith only [T.depths.floor i,T.saved i]

theorem reduced_order : Antitone (T.t₀ - P.savedDepth hu₀) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  rw [Pi.sub_apply,Pi.sub_apply]
  linarith only [T.depths.separated T.pos hl,T.saved i,P.saved_nonneg hu₀ j]

theorem shift_le (hv : v ∈ points E S) (k : P.ColumnsOf) :
    P.extraShift v hu₀ k ≤ T.W := by
  refine le_trans ?_ (T.bias v hv k.1)
  rcases k with ⟨i,k⟩
  change Option P.plan.Out at i
  cases i with
  | none =>
    change (2*(k.val:ℝ)-↑(2*m:ℕ)) * (u₀ * flagRate q₀ v.resPrime.val / 2) ≤
      u₀ * P.bias v (Index.main _)
    rw [P.bias_main]
    have hk : (k.val:ℝ) ≤ ↑(2*m:ℕ) := by
      exact_mod_cast Nat.le_of_lt_succ (show k.val < 2*m+1 from k.isLt)
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hu₀
      (flagRate_nonneg q₀ v.resPrime.prop))]
  | some l =>
    change (2*(k.val:ℝ)-↑(0:ℕ)) * 0 ≤ u₀ * P.bias v (Index.scalar _ l)
    rw [P.bias_scalar,mul_zero,mul_zero]

theorem shift_ge (hv : v ∈ points E S) (k : P.ColumnsOf) :
    -T.W ≤ P.extraShift v hu₀ k :=
  (neg_le_neg (T.bias v hv k.1)).trans (P.depth_floor (v:=v) hu₀ k.1 k.2)

theorem shifted_nonneg (hv : v ∈ points E S) (k : P.ColumnsOf) :
    0 ≤ P.changed v T.t₀ hu₀ k := by
  rw [changed,ordinary]
  linarith only [T.shift_ge v hv k,T.depths.floor k.1]

theorem shifted_prior (hv : v ∈ points E S) (i j : P.ColumnsOf)
    (hi : i ∈ prior P.Dimensions j) :
    P.changed v T.t₀ hu₀ j ≤ P.changed v T.t₀ hu₀ i := by
  rcases (Metric.prior_iff _ _ _).mp hi with hlt|⟨he,hk⟩
  · have h₁ := T.depths.gap _ _ hlt
    have h₂ := mul_le_mul_of_nonneg_right T.pos (T.hn j.1)
    rw [changed,changed,ordinary,ordinary]
    linarith only [T.shift_le v hv j,T.shift_ge v hv i,h₁,h₂]
  · rcases i with ⟨a,i⟩
    rcases j with ⟨b,j⟩
    change a = b at he
    subst b
    unfold changed ordinary extraShift
    refine add_le_add le_rfl ?_
    have hl : (j.val:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast (show j.val < i.val from hk).le
    change (2*(j.val:ℝ)-↑(P.Dimensions a)) * (P.sheets hu₀ a).shift v ≤
      (2*(i.val:ℝ)-↑(P.Dimensions a)) * (P.sheets hu₀ a).shift v
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) ((P.sheets hu₀ a).pos v)

def headroom (U : ℝ) : Prop := ∀ i, T.t₀ i + T.W ≤ U

theorem eventually_headroom : ∀ᶠ U in atTop, T.headroom U :=
  eventually_all.mpr fun _ => eventually_ge_atTop _

theorem shifted_order (hv : v ∈ points E S) {U : ℝ} (h : T.headroom U) :
    letI := rowOrder P.Packets P.Dimensions
    Antitone (Sum.elim (fun _ : P.Packets => U) (P.changed v T.t₀ hu₀)) := by
  apply P.antitone_rows U _ (T.shifted_prior v hv)
  exact fun i => (add_le_add le_rfl (T.shift_le v hv i)).trans (h i.1)

variable {U : ℝ}

theorem headroom.bounds (h : T.headroom U) (i : Index P.plan.process.grade) :
    T.t₀ i + 1 ≤ U := (add_le_add le_rfl T.pos).trans (h i)

theorem headroom.base (h : T.headroom U) (i : Index P.plan.process.grade) :
    T.t₀ i ≤ U := (le_add_of_nonneg_right (zero_le_one.trans T.pos)).trans (h i)

theorem headroom.reduced (h : T.headroom U) (i : Index P.plan.process.grade) :
    (T.t₀ - P.savedDepth hu₀) i ≤ U :=
  (sub_le_self _ (P.saved_nonneg hu₀ i)).trans (h.base T i)

theorem headroom.shift (h : T.headroom U) (hv : v ∈ points E S) (k : P.ColumnsOf) :
    P.changed v T.t₀ hu₀ k ≤ U :=
  (add_le_add le_rfl (T.shift_le v hv k)).trans (h k.1)

#print axioms reduced_order
#print axioms shifted_order

end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
