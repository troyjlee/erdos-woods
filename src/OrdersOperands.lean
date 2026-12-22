import OrdersPrecision
import OAI.NumberTheory.Beal.JetBounds.OverlapDescent

/-!
# Digit maps for a marker tuple and a filtered tuple

The tuple sizes need not agree. The kernel of the digit map is exactly
the image of multiplication by the smaller modulus.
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
open Filter

abbrev Operands (K : Type) [Field K] (γ r : Type) (m : ℕ) :=
  (γ → ModO K m) × (r → ModO K m)

section
omit [NumberField K]
variable {M N : ℕ} {r ι : Type} {u : Ultrafilter ι}
open FlagOverlap

def shrink (h : M ∣ N) (i : ι) : Operands K γ r N →+ Operands K γ r M :=
  (FlagOverlap.lower h i).prodMap (FlagOverlap.lower h i)

theorem shrink_surj (h : M ∣ N) :
    ∀ᶠ (i : ι) in u, Function.Surjective (shrink (K:=K) (γ:=γ) (r:=r) h i) := by
  filter_upwards [surj_lower (K:=K) γ h, surj_lower (K:=K) r h] with i H G x
  obtain ⟨y,hy⟩ := H x.1
  obtain ⟨z,hz⟩ := G x.2
  exact ⟨(y,z), Prod.ext hy hz⟩

theorem times_nat (M N : ℕ) (i : ι) (x : r → ModO K N) :
    times r N (M : 𝓞 K) i x = M • x := by
  ext j
  change modO N (M : 𝓞 K) * x j = M • x j
  rw [map_natCast,nsmul_eq_mul]

def scalePair (N : ℕ) (a : 𝓞 K) (i : ι) : Operands K γ r N →+ Operands K γ r N :=
  (times γ N a i).prodMap (times r N a i)

theorem scale_natural (M N : ℕ) (i : ι) (x : Operands K γ r N) :
    scalePair N (M : 𝓞 K) i x = M • x :=
  Prod.ext (times_nat M N i _) (times_nat M N i _)

theorem shrink_kernel (h : M ∣ N) (i : ι) (x : Operands K γ r N) (hx : shrink h i x = 0) :
    ∃ z, scalePair N (M : 𝓞 K) i z = x := by
  choose y hy using fun k => down_ker h i (x.1 k) (congrFun (congrArg Prod.fst hx) k)
  choose z hz using fun k => down_ker h i (x.2 k) (congrFun (congrArg Prod.snd hx) k)
  exact ⟨(y,z), Prod.ext (funext hy) (funext hz)⟩

end

section
variable {M N : ℕ} {r ι : Type} {u : Ultrafilter ι}
variable [Fintype γ] [Fintype r] [NeZero M] [NeZero N]
variable {L : Series u} {I : Sector}

theorem shorten {U : BProbe L I (fun _ => γ → ModO K N)}
    (G : BProbe L I (fun _ => r → ModO K N))
    (f : ∀ _ : ι, (r → ModO K N) →+ (γ → ModO K N))
    {D : ℝ} (hd : 0 ≤ D) (hc : U.Ceil D) (h : M ∣ N)
    (hk : U.pull (times γ N (M : 𝓞 K)) = ⊥) :
    ∃ Q : BProbe L I (fun _ => Operands K γ r M), Q.pull (shrink h) = common U G f ∧
      Q.Ceil D ∧ Q.cap = (common U G f).cap := by
  have hkill := common_kill G f (scalePair N (M : 𝓞 K)) _ hk (by
    intro i x
    rw [scale_natural,times_nat,map_nsmul])
  obtain ⟨Q,he,hd'⟩ := exists_descend hd ((hc.pull hd _).of_le inf_le_left)
    (shrink h) (shrink_surj h) _ hkill (shrink_kernel h)
  exact ⟨Q,he,hd',by rw [common,← he, cap_pull _ Q (shrink_surj h)]⟩

end
#print axioms shorten
end ErdosWoods.Comparison.Orders.Jet
