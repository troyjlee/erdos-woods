import OrdersSweepPivot
import SpectralJetUnit
import SpectralVisible

/-!
# The submodule of supplied jets and cancellation of integral pivots
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep (see)
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X} {I : Sector}
  {t a d h : ℝ} {g : Band} {W : World L.series} {r : X → 𝓞 K}
  (T : Frame L.series P b) (s : Jets.Slot v.resPrime K) (j : ℕ)
variable {U : Reading L.series E}

abbrev jetVisible (T : Frame L.series P b) (I : Sector) (s : Jets.Slot v.resPrime K)
    (j : ℕ) (g : Band) (U : Reading L.series E) (h : ℝ) :
    Submodule (𝓞 K) (X → 𝓞 K) :=
  Sweep.channel T I U s j (Strip.rect b g h)

theorem mem_jet (hr : E.Typed I r) :
    r ∈ jetVisible T I s j g U h ↔ watch T I s j g E h r ≤ U := by
  constructor
  · intro hb
    exact Read.le_iff.mpr fun W x hx => (sees_watch T s j hr).mpr ⟨hx.assigns,hb W x hx⟩
  intro hv W x hx
  exact ((sees_watch T s j hr).mp (hx.mono hv)).2

theorem jet_of_visible (hr : E.Typed I r) (hh : 0 ≤ h)
    (hv : r ∈ visible (𝓞 K) U h) : r ∈ jetVisible T I s j g U h :=
  (mem_jet T s j hr).mpr ((from_literal T s j hr hh).trans (mem_visible.mp hv))

theorem jet_divide {z : 𝓞 K} (hz : CanCancel T z)
    (hr : z • r ∈ jetVisible T I s j g U h) : r ∈ jetVisible T I s j g U h := by
  obtain ⟨y,hy⟩ := hz
  intro W x hx
  have hs := (hr W x hx).mul_const (T.stable_jet _ _ _ _) (fun i => T.global i y)
  have he : T.push W (fun i ω => r (x i ω)) =
      (fun i ω => T.global i y * T.push W (fun k a => (z • r) (x k a)) i ω) := by
    change T.push W _ = fun i ω => T.global i y * T.global i (z * r (x i ω))
    exact funext fun i => funext fun ω => by rw [map_mul,←mul_assoc,hy i,one_mul];rfl
  rw [he]
  exact hs

#print axioms jet_divide

end ErdosWoods.Comparison.Orders.Tree.Polar
