import OrdersFieldLift
import OrdersTriangularPrice

/-!
# Realizing a filtration from field rows and scalar height inequalities

A separating height is chosen for each ordered stage. The scalar
inequalities concern just the panel endpoints and the stage data.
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

namespace Channels
variable (U : Channels R γ J) [Fintype γ]
open ErdosWoods.Comparison.Orders.Filtration
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {E : γ → Column N → 𝓞 K}
variable {S : α → Finset (Jets.Slot v.resPrime K)} {t : α → ℝ}

variable {F : Matrix (Column N) (Column N) (𝓞 K)} {d : Column N → ℝ}
variable {u : α → ℝ}


variable {X₀ : γ → Column N → K} {m r₀ : 𝓞 K}
variable {a : α} {H : β → Stage P}

/-- Conditions in a single panel after both clearings. The claimed
gain remains over the number field, independent of the second clearing. -/
theorem triangulated_of_field
    (ha : a ∈ R.parts)
    (C : Stage.FieldLifts N H (S a) X₀ (U.orderAt a))
    (hm : m ≠ 0) (hr : r₀ ≠ 0) (ch : C.Integral m r₀ E)
    (hg : u a ≤ C.gain m n)
    (hF : F = Stage.gauges N H)
    (hn : 2*n ≤ b.n)
    (hw : ∀ i, ∀ j ∈ U.index a i, U.depth a i j ≤ n)
    (hs : ∀ s ∈ S a, s.1 ≤ b.shifts)
    (hi : ∀ i, ∀ s ∈ (H i).main ++ (H i).offset, s ∈ S a)
    (hp : ∀ i, 2*(N i*(H i).main.length+(H i).offset.length) ≤ b.n)
    (he : (R.band a).hi * t a ≤ b.energy)
    (z : β → ℝ) (hz : ∀ i, 0 ≤ z i) (ht : ∀ i, z i ≤ t a)
    (hc : ∀ i, (H i).cost (N i) (m*r₀) ≤ (R.band a).lo * z i)
    (hd : ∀ k, 0 ≤ d k)
    (hgap : ∀ i, ∀ k : Column N, k.1 < i → z i ≤ d k)
    (htap : ∀ i, ∀ k : Rows (N i),
      P.w (H i).phase ((H i).base * monomial (H i).z k) ≤ (R.band a).lo * d ⟨i,k⟩) :
    U.Triangulated E F d b a (t a) (u a) (S a) := by
  have hflat (i : β) : (Strip.rect b (R.band a) (z i)).Flat (R.band a) (z i) :=
    Strip.rect_flat (hz i) (le_trans
      (mul_le_mul_of_nonneg_left (ht i) (R.band a).hi_pos.le) he)
  refine ⟨H,m*r₀,n,C.convert ch,hF,mul_ne_zero hm hr,hs,hn,hw,?_,?_⟩
  · refine ⟨⟨fun i => Strip.rect b (R.band a) (z i),?_,?_,?_⟩⟩
    · intro i
      exact (Strip.le_rect ((hz i).trans (ht i))).mpr
        ⟨(hflat i).onBand,(hflat i).ceil.mono (ht i)⟩
    · intro i
      exact ⟨hi i,hp i,⟨R.base,R.period,(hflat i).onBand.mono (R.under a ha)⟩,
        high_rect (hflat i) (hc i),fun k => hd ⟨i,k⟩,htap i⟩
    · exact fun i k hk => (hflat i).ceil.mono (hgap i k hk)
  · rwa [C.gain_after hm hr ch (fun s _ => U.order_bound ha hw s) hi]

#print axioms triangulated_of_field
end Channels
end ErdosWoods.Comparison.Orders.Jet
