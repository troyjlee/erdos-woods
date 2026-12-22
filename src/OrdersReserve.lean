import OrdersBench

/-!
# Warm and cold readings of the same packet family

Only the near places use a swap with the independent reserve. Distant
places read the original prior at a lower depth. The loss from the
extended reserve is charged by the product formula exactly once.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open ErdosWoods.Comparison.Orders.Symmetric
variable {J X : Type} [Finite X] [Nonempty X] [Fintype J]
variable {A : Env X} {N : J → ℕ} {I : J → Type} [∀ j, Fintype (I j)] {q : ℚ} {r₀ : Radicals q K}
namespace Bench
variable {B : Bench r₀ A N I}
local notation "W₀" => ErdosWoods.Comparison.Orders.Window

structure Reserve (B : Bench r₀ A N I) where
  /-- Background gates are charged at the same reduced depth in either lab. -/
  fixed : Test K A
  basic_fixed : fixed.Taps
  prior : Test K A
  taps : Test K A
  join : B.start = taps + prior
  pure : taps.Pure
  mixed : FinPlace K → Test K A
  plain : ∀ v, (mixed v).Pure
  archive : Test K A
  enlarged : Test K A
  basic : archive.Pure
  ext : enlarged.Pure
  depth : FinPlace K → ℝ
  range : ∀ v, depth v ∈ Set.Icc (0:ℝ) 1
  positive : ∀ v, 0 < depth v
  cap : FinPlace K → ℝ
  overlap : FinPlace K → ℝ
  added : ℝ

namespace Reserve
variable (H : Reserve B)

def window : W₀ K A where
  places := B.small
  κ := B.κ
  pos := B.pos
  markers := H.prior
  taps := H.mixed
  archive := H.archive
  enlarged := H.enlarged
  depth := H.depth
  range := H.range
  taps_pure := H.plain
  archive_pure := H.basic
  enlarged_pure := H.ext

structure Checked : Prop where
  prior : ∀ v ∈ B.small ∪ B.remote, ∀ L : ScaledModel v B.κ,
    L.testPrice.cost (H.prior.scale (H.depth v)) ≤ H.cap v + L.testPrice.cost (H.fixed.scale (H.depth v))
  /-- The mixed observation already contains the reserve archive. The extension
  deficit is measured relative to that same archive, so the two terms cancel. -/
  exchange : ∀ v ∈ B.small, ∀ L : ScaledModel v B.κ,
    L.testPrice.cost (B.flagged v) + L.testPrice.cost H.enlarged +
      (H.overlap v - H.added) ≤
      L.testPrice.cost (H.mixed v + H.prior)

def baseTap (v : FinPlace K) := if v ∈ B.small then H.mixed v else H.taps

def saved (C : TestPrice K) (v : FinPlace K) :=
  H.depth v * (C.cost (H.baseTap v + H.prior) - C.cost (H.baseTap v) - C.cost H.fixed) - H.cap v

def exchangeTerm (C : TestPrice K) (v : FinPlace K) :=
  C.cost B.start + C.cost H.enlarged - H.added +
    H.overlap v - C.cost (H.mixed v + H.prior)

variable (P : System K)

theorem Checked.reduced (hc : H.Checked) (v : FinPlace K) (hv : v ∈ B.small ∪ B.remote) :
    (P.W v B.κ).cost (H.prior.scale (H.depth v)) ≤
      H.cap v + H.depth v * P.C.cost H.fixed := by
  have hs : (P.W v B.κ).cost (H.prior.scale (H.depth v)) ≤
        H.cap v + (P.W v B.κ).cost (H.fixed.scale (H.depth v)) :=
    (P.W_transfer v B.pos).le (.cost _) (.add (.const _) (.cost _)) (hc.prior v hv)
  have hf : (H.fixed.scale (H.depth v)).Taps := by
    have hb := H.basic_fixed
    generalize H.fixed = D at *
    induction D using Test.induct2 <;> simp_all [Test.Taps]
  rw [P.taps v B.pos hf,P.C_scale (H.positive _)] at hs
  exact hs

theorem near (hc : H.Checked) :
    ∑ v ∈ B.small, v.place.weight * (H.saved P.C v + H.exchangeTerm P.C v) ≤
      (∑ v ∈ B.small, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost (B.flagged v))) +
        B.κ * H.enlarged.fee := by
  have := Cone.costs
  have := bose
  have := profiles
  refine le_trans ?_ (add_le_add (le_refl _) (P.pf_pure B.pos B.small H.ext))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  have h₁ := Checked.reduced H P hc v (Finset.mem_union_left _ hv)
  have h₂ : (P.W v B.κ).cost (B.flagged v) + (P.W v B.κ).cost H.enlarged +
        (H.overlap v - H.added) ≤
      (P.W v B.κ).cost (H.mixed v + H.prior) :=
    (P.W_transfer v B.pos).le (.add (.add (.cost _) (.cost _)) (.const _))
      (.cost _) (hc.exchange v hv)
  have h₄ := P.recession_add v B.pos (H.range v) (H.plain v) H.prior
  simp only [saved,baseTap,hv,ite_true,exchangeTerm]
  linarith only [h₁,h₂,h₄]

theorem far (hc : H.Checked) :
    ∑ v ∈ B.remote, v.place.weight * H.saved P.C v ≤
      ∑ v ∈ B.remote, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost B.start) := by
  have := Cone.costs
  have := bose
  have := profiles
  refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  have h₁ := Checked.reduced H P hc v (Finset.mem_union_right _ hv)
  have h₂ := P.recession_add v B.pos (H.range v) H.pure H.prior
  simp only [saved,baseTap,Finset.disjoint_right.mp B.separate hv,ite_false,H.join]
  linarith only [h₁,h₂]

def warm (C : TestPrice K) :=
  (∑ v ∈ B.small ∪ B.remote, v.place.weight * H.saved C v) +
    ∑ v ∈ B.small, v.place.weight * H.exchangeTerm C v

def cold (C : TestPrice K) :=
  C.cost B.reduced - C.cost B.start + B.κ * (B.T.fee + H.enlarged.fee)

theorem compare [IsGalois ℚ K] (hc : H.Checked) : H.warm P.C ≤ H.cold P.C := by
  have hn := H.near P hc
  simp only [mul_add,Finset.sum_add_distrib] at hn
  rw [warm,cold,Finset.sum_union B.separate,mul_add]
  linarith only [hn,H.far P hc,B.pf P]

end Reserve
end Bench
#print axioms Bench.Reserve.compare
end ErdosWoods.Comparison.Orders.Discount
