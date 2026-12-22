import SelectedArchiveFar

/-! # Summing separate Frobenius discounts over disjoint pieces of one marker -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Jets Real
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ σ : Gal(K/ℚ)} {D B : Band}
open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
  {j : s.Leaf} {i : b}

namespace Archive

variable [L.WindowLaws] {x : X → 𝓞 K} (hx : A.Typed I x)

open Finset
theorem cut_old {ι : Type} (G : ι → Band) (d : Finset ι) (r : ι → ℝ) (hd : d.Nonempty)
    (hcover : ∀ z ∈ D, ∃ i ∈ d, z ∈ G i)
    (hc : ∑ i ∈ d, (G i).len = D.len)
    (h : ∀ i ∈ d, ((Jet.leaf σ hx (G i) t).read L).UB (S.read L)
      (Asymptotic.const L.U (I.mass * ((G i).len * t - r i)))) :
    ((Jet.leaf σ hx D t).read L).UB (S.read L)
      (Asymptotic.const L.U (I.mass * (D.len * t - ∑ i ∈ d, r i))) := by
  rw [←hc, sum_mul, ←sum_sub_distrib, Finset.mul_sum, map_sum]
  refine (Read.ub_finset_sup (S:=fun _ => S.read L) h).mono ?_ (Finset.sup_le fun _ _ => le_rfl)
  refine Read.le_iff.mpr fun W w hw => ?_
  have ha := hw.assigns
  rw [World.sees_finset_sup] at hw
  simp only [Jet.leaf,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,Win.sees_read,
    Band.lid_zero] at hw ⊢
  refine ⟨ha, ScaledModel.RealizesProfile.of_cover (s:=d) (f:=fun i => (G i).up 0 t)
    (fun i hi => (hw.2 i hi).2)
    (fun i _ => ((G i).window_up ..).toRadial) (D.window_up ..).toRadial ?_⟩
  intro z hz
  by_cases e : z ∈ D
  · obtain ⟨i,hi,hz⟩ := hcover z e
    exact ⟨i,hi,by rw [D.up_of_mem _ _ e,(G i).up_of_mem _ _ hz]⟩
  · obtain ⟨i,hi⟩ := hd
    exact ⟨i,hi,by rw [D.up_of_notMem _ _ e]; exact ((G i).window_up ..).le hz⟩

theorem no_discount (ht : 0 ≤ t) :
    ((Jet.leaf σ hx D t).read L).UB (S.read L)
      (Asymptotic.const L.U (I.mass * (D.len * t - 0))) := by
  rw [Jet.leaf,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,sub_zero]
  simpa only [zero_mul,add_zero] using!
    ((Win.read_ub_bot L (Win.marker I ((fun r => σ⁻¹ • r) ∘ x) (hx.post _)) (D:=D)
      ht (le_refl 0)).mono le_rfl (bot_le (a:=S.read L)))

#print axioms cut_old

end Archive
end ErdosWoods.Comparison.Orders.Tree
