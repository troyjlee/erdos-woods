import OrdersRawPrice

/-!
# Saving the common tap depth from all marker capacities
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

namespace Raw
variable {z : Raw K b A q} {C : Circuit K b A q}
  {E : s.Leaf → b → b → 𝓞 K} {B : Finset s.Leaf}

open Real Filter Profile
variable {v : FinPlace K} {L : ScaledModel v κ} {W : World L.series} {w : Signal W X}
  {m : ℕ} {H d : ℝ}
  {μ : Type} [Fintype μ] {F : μ → Mark K Unit s}

def solo (z : Raw K b A q) (F : μ → Mark K Unit s) (t : ℝ) :=
  marks (fun _ => z) F t

theorem marker_price (L : ScaledModel v κ) [L.WindowLaws] (z : Raw K b A q)
    (F : μ → Mark K Unit s) (hu : u ≤ d) :
    ((z.solo F d).read L).UB (z.all L u) (Asymptotic.const L.U (budget q b F (d-u))) := by
  rw [solo,marks,Test.read_sum,budget,map_sum]
  refine (Read.ub_finset_sup (S:=fun _ => z.all L u) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro i _
  have h := cap L z (F i).leaf (F i).label (F i).band d (sub_nonneg.mpr hu)
  rw [sub_sub_cancel] at h
  apply h.mono le_rfl
  rw [line,Test.read_sum]
  apply Finset.sup_le
  intro k _
  rw [Jet.leaf,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl]
  refine (Win.read_le_tap _ _ le_rfl).trans (Read.le_iff.mpr fun W w hw =>
    World.sees_tap.mpr ⟨hw.assigns,?_⟩)
  exact (all_at hw (F i).leaf k).map (fun _ x => (F i).label⁻¹ • x)

theorem front_price (L : ScaledModel v κ) (C : Circuit K b A q) (m : ℕ) [NeZero m]
    (hu : u ≤ t) :
    ((C.bothTaps m t u).read L).UB ((C.literal u).read L)
      (Asymptotic.const L.U ((t-u)*Circuit.headRate I K b m)) := by
  rw [Circuit.both_read,Circuit.literal_read]
  let f := Circuit.low K b m ∘ C.bundle
  have h := Read.tap_ub (L:=L.series) (up t) (up u) (f:=fun _ => f)
    (A:=fun _ => A) (Eventually.of_forall fun _ => C.typed_bundle.post (Circuit.low K b m))
  have ht : (Read.tap (up t) (fun _ => f) : Reading L.series A).UB (Read.tap (up u) (fun _ => f))
      (Asymptotic.const L.U (I.mass*(t-u)*log (Set.range f).ncard)) := by
    simpa [Asymptotic.mk_const,sub_nonneg.mpr hu] using h
  have hs : (Read.tap (up u) (fun _ => f) : Reading L.series A) ≤
      Read.tap (up u) (fun _ => C.bundle) := by
    refine Read.le_iff.mpr fun W w hw => World.sees_tap.mpr ⟨hw.assigns,?_⟩
    exact (World.sees_tap.mp hw).2.map (fun _ => Circuit.low K b m)
  refine ((ht.sup_left _).mono le_rfl (sup_le le_rfl hs)).weaken
    (Asymptotic.const_le.mpr ?_)
  rw [mul_comm I.mass,mul_assoc,←Circuit.prefix_rate]
  have hi : 0 < (Set.range f).ncard :=
    (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) ?_) I.mass_pos.le) (sub_nonneg.mpr hu)
  exact Nat.cast_le.mpr (Set.ncard_le_card _)

#print axioms marker_price
#print axioms front_price
end Raw
end ErdosWoods.Comparison.Orders.Tree
