import OrdersLinks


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
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]

/-- A single algebraic entry supplies the requested powers on all
admissible shifts of one band. -/
def projects (T : Frame Z.series P b) (W : World Z.series) (c : Cut)
    (τ : Gal(K/ℚ)) (D : Band) (j : ℕ) (t : ℝ)
    (y : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∀ m : ℕ, m ≤ b.shifts → 2*j ≤ b.n →
    ∀ g : Strip b, g.Wants (freq v κ m) D t →
      W.Supplies c (T.jet c.J (m,emb v τ) j g) (T.push W y)

namespace Channels
variable (U : Channels R γ J)
variable (τ : γ → Gal(K/ℚ)) (D : γ → Band) (k : γ → ℕ)

/-- The demand at a local slot is part of the corresponding global
channel, with exactly the stated order. -/
def Matches : Prop :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i,
    (U.slot j).2 = emb v (τ i) ∧ U.depth a i j = k i ∧
    ∀ u ∈ R.band a, (v.resPrime.val : ℝ)^(U.slot j).1 * u ∈ D i

theorem receives (T : Frame Z.series P b) {y : W.Val (fun _ => γ → 𝓞 K)}
    (hκ : 0 < κ) (hd : 0 ≤ d) (hH : 0 ≤ H) (hc : U.Covers b) (hm : U.Matches τ D k)
    (flat : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (d+H)).Flat (R.band a) (d+H))
    (hy : Tapped W c d 0 y)
    (hp : ∀ i, projects T W c (τ i) ((D i).scale κ ‹0 < κ›) (k i)
      (d+H) (fun a ω => y a ω i)) :
    Gets W c d (U.separate T c.J (fun _ => H))
      (fun a ω => residue (v.resPrime.val ^ b.n) (y a ω)) := by
  have hbase : Gets W c d ⊥ (fun a ω => residue (v.resPrime.val ^ b.n) (y a ω)) :=
    FlagOverlap.basal (x:=fun i a ω => y a ω i) hy _
  refine gets_all hbase fun i _ => ?_
  rw [gets_pull hd hbase]
  have hi : Gets W c d ⊥ (fun a ω => modO (v.resPrime.val ^ b.n) (y a ω i)) :=
    gets_bot.mpr ((hy i).send_exact fun _ => (modO _).toAddMonoidHom)
  change Gets W c d ((U.marker T c.J (fun _ => H) i).pull T.lit)
    (fun a ω => modO (v.resPrime.val ^ b.n) (y a ω i))
  rw [gets_pull hd hi]
  let x : W.Val (fun _ => 𝓞 K) := fun a ω => y a ω i
  change Gets W c d _ (T.push W x)
  have hz : Gets W c d ⊥ (T.push W x) :=
    gets_bot.mpr ((hy i).send_exact fun i => (T.global i).toAddMonoidHom)
  refine gets_all hz fun a ha => gets_all hz fun j hj => ?_
  obtain ⟨hs, hu⟩ := hc a ha i j hj
  obtain ⟨he,hk,hw⟩ := hm a ha i j hj
  let g := Strip.rect b (R.band a) (d+H)
  have hg : g.Flat (R.band a) (d+H) := flat a ha
  have wants : g.Wants (freq v κ (U.slot j).1) ((D i).scale κ ‹0 < κ›) (d+H) := by
    refine ⟨hg.ceil,fun r _ hr => hg.onBand fun hr' => hr ?_⟩
    rw [freq,mul_assoc,Band.mul_mem_scale]
    exact hw r hr'
  rw [hk] at hu ⊢
  have hm' : U.slot j = ((U.slot j).1,emb v (τ i)) := Prod.ext rfl he
  rw [hm']
  refine (FlagOverlap.gets_cool hd hz (hp i _ hs hu g wants)).mono ?_
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc'⟩ := (Strip.le_rect (b:=b) (D:=R.band a) hH).mp le_rfl
  refine T.jet_mono _ _ _ (ho.le fun r hr => (hc' r ((R.band a).mem_pos hr)).trans ?_)
  rw [g.cool_apply hd,hg.of_mem hr,add_sub_cancel_left]
  exact le_max_right ..

end Channels

#print axioms Channels.receives
end ErdosWoods.Comparison.Orders.Jet
