import OrdersChannels

/-!
# Reading the marked packet on its image

The assignment records the algebraic relation between independent marker
rows and the slots of a common symmetric block. The analytic statement
below is deduced directly from this relation, with the only precision
condition being the order of each requested layer.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
variable {n : ℕ}

def packet {ι r : Type} [Fintype r] (m : ℕ) (E : γ → r → 𝓞 K) (_ : ι) :
    (r → ModO K m) →+ (γ → ModO K m) where
  toFun x i := form m (E i) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

namespace Channels
variable (U : Channels R γ J) [Fintype γ]

def Assigned (E : γ → Rows n → 𝓞 K) :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i,
    ∃ r : Rows n, let s := U.slot j
                  s ∈ R.main a ++ R.offset a ∧
                  U.depth a i j ≤ order (R.main a) (R.offset a) s r ∧
                  P.of ∘ E i = rho n (R.matrix a s) r

theorem joint (T : Frame Z.series P b) (I : Sector) (t : α → ℝ)
    (E : γ → Rows n → 𝓞 K) (he : U.Assigned E)
    (hs : ∀ a ∈ R.parts, ∀ i ∈ R.main a ++ R.offset a, i.1 ≤ b.shifts)
    (hp : ∀ a ∈ R.parts, R.precisionNeeded n a ≤ b.n) :
    (U.separate T I t).pull (packet (v.resPrime.val ^ b.n) E) ≤ R.test T I n t := by
  rw [separate,bundle,pull_finset_sup]
  refine Finset.sup_le fun i _ => ?_
  rw [pull_pull (((U.marker T I t i).pull T.lit)) (coordinate _ i)]
  change ((U.marker T I t i).pull T.lit).pull
    (fun _ => form (v.resPrime.val ^ b.n) (E i)) ≤ _
  rw [marker,pull_finset_sup,pull_finset_sup,Panels.test,pull_finset_sup]
  refine Finset.sup_mono_fun fun a ha => ?_
  let g := Strip.rect b (R.band a) (t a)
  rw [aligned,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_le fun j hj => ?_
  obtain ⟨r,hmem,hdepth,heq⟩ := he a ha i j hj
  let s := U.slot j
  have hw := hs a ha s hmem
  have hg := gallery_rows T I hw (R.matrix a) (R.main a) (R.offset a) n g
  have hr := read_le_rows T I s (rho n (R.matrix a s)) (order (R.main a) (R.offset a) s) g r
  have hb := limit_order (b := b) (R.main a) (R.offset a) s (hp a ha) r
  rw [← arithmetic_row T I (E i), heq]
  refine pull_mono _ (le_trans (pull_mono _ ?_) (hr.trans hg))
  exact depth_mono T I hw hb hdepth g

end Channels
#print axioms Channels.joint
end ErdosWoods.Comparison.Orders.Jet
