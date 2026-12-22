import SelectedArchiveServe
import OrdersPoles

/-! # Saving the Frobenius overlap on an old subband -/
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
open NeutralSubstitution
variable [IsGalois ℚ K] [Profiles] [L.WindowLaws]
  {x : X → 𝓞 K} (hx : A.Typed I x)

omit [L.WindowLaws] in
theorem realizes (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hm : ∀ z ∈ D, z / v.resPrime.val ∈ B)
    (hd : ∀ z ∈ D, κ * log v.resPrime.val / z ≤ t)
    (hw : W.Sees ((Jet.leaf τ hx B t).read L) w) :
    L.RealizesProfile W (.full I) (D.lid 0 0 (κ*log v.resPrime.val))
      ((twist v τ)⁻¹ • (fun i a => x (w i a) : W.Val (fun _ => 𝓞 K))) := by
  have hp := prime_pos v.resPrime
  have hz₀ := mul_pos hk (prime_log_pos v.resPrime)
  have hs : Discount.Sends L W (.full I) τ B 1 t (fun i a => x (w i a)) := by
    intro P b T h _ _ g hg
    exact World.supplies_full.mpr (Jet.leaf_sends h τ hx B t 0 (Nat.zero_le _) hg.le W w hw)
  rw [Jet.leaf,Test.read_win,Win.slope_one (w := Win.marker _ _ _) rfl,
    Win.sees_read, Band.lid_zero] at hw
  have hh : L.RealizesProfile W (.full I) (B.up 0 t)
      (τ⁻¹ • (fun i a => x (w i a) : W.Val (fun _ => 𝓞 K))) := hw.2
  refine Discount.delivers hk hu (D.window_lid ..) le_rfl ht ?_ ?_ hs
    (World.hasTapMod_of_nonpos (Ready.typed hh) (Ready.floor hh) le_rfl)
  · intro z hz
    simp only [Nat.cast_one, one_mul, sub_zero]
    by_cases h : z ∈ D
    · rw [D.lid_of_mem _ _ _ h, zero_add, max_eq_right (div_nonneg hz₀.le hz.le),
        mul_div_cancel₀ _ hz.ne']
    rw [D.lid_of_notMem _ _ _ h, mul_zero]
    exact hz₀.le
  · intro z hz
    by_cases h : (v.resPrime.val : ℝ)*z ∈ D
    · have hm' := hm _ h
      rw [mul_div_cancel_left₀ _ hp.ne'] at hm'
      rw [D.lid_of_mem _ _ _ h,zero_add,B.up_of_mem _ _ hm']
      exact max_le_max_left _ (hd _ h)
    rw [D.lid_of_notMem _ _ _ h]
    exact (B.window_up ..).le hz

theorem old_discount (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hm : ∀ z ∈ D, z / v.resPrime.val ∈ B)
    (hd : ∀ z ∈ D, κ * log v.resPrime.val / z ≤ t)
    (he : twist v τ = σ) (hs : Jet.leaf τ hx B t ≤ S) :
    ((Jet.leaf σ hx D t).read L).UB (S.read L)
      (Asymptotic.const L.U (I.mass * (D.len * t - (κ*log v.resPrime.val) * D.width))) := by
  subst σ
  rw [Jet.leaf, Test.read_win, Win.slope_one (w:=Win.marker _ _ _) rfl, sub_eq_add_neg, ← neg_mul]
  refine (Win.read_ub_excess L (Win.marker I ((fun r => (twist v τ)⁻¹ • r) ∘ x) (hx.post _))
    (D:=D) (a:=t) (b:=-(κ*log v.resPrime.val)) (h:=t) (s:=0) (h':=0) (s':=κ*log v.resPrime.val)
    (fun z hz => by rw [neg_div, ← sub_eq_add_neg]; exact sub_nonneg.mpr (hd z hz))
    (fun z _ => by rw [neg_div]; simp)).mono le_rfl ?_
  refine Read.le_iff.mpr fun W w hw => ?_
  rw [Win.sees_read]
  obtain ⟨T,rfl⟩ := exists_add_of_le hs
  rw [Test.read_add,World.sees_sup] at hw
  exact ⟨hw.1.assigns,realizes hx hk hu ht hm hd hw.1⟩

#print axioms old_discount
end Archive
end ErdosWoods.Comparison.Orders.Tree
