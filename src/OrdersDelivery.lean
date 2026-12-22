import OrdersAssignment
import OrdersMultiplication

/-!
# Delivering marked coordinates at every shift

A delivery works at every finite place, every dilation of the test and
all shifts permitted by a frame. It gives both the shifted profiles used
in the overlap and the unshifted profiles used in the neutral comparison.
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
open Jets
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {τ : Gal(K/ℚ)} {n : ℕ} {T R : Test K A} {x y z : X → 𝓞 K} {I : Sector}

theorem project_supplies {P : Prism v.resPrime K} {b : Budget v.resPrime}
    {F : Frame L.series P b} {a : W.Val (fun _ => 𝓞 K)}
    (h : Jet.projects F W (.full c.J) τ D n t a) :
    Jet.projects F W c τ D n t a := by
  intro m hm hn g hg
  have h₁ := World.supplies_full.mp (h m hm hn g hg)
  change W.Has (F.jet c.J (m,emb v τ) n g).raw (F.push W a) at h₁
  rw [← Probe.res_focus (F.jet c.J (m,emb v τ) n g).raw 0 c.le, World.has_res c.le] at h₁
  exact h₁.2

def deliversOn (T : Test K A) (I : Sector) (κ : ℝ) (τ : Gal(K/ℚ)) (D : Band)
    (n : ℕ) (t : ℝ) (f : X → 𝓞 K) :=
  ∀ (v : FinPlace K) (u : ℝ), 0 < u → u ≤ 1 → ∀ (L : ScaledModel v κ)
    (W : World L.series) (w : W.Val (fun _ => X)), W.Sees ((T.scale u).read L) w →
    ∀ {P : Prism v.resPrime K} {b : Budget v.resPrime} (F : Frame L.series P b), Ready F →
      Jet.projects F W (.full I) τ D n (u*t) (fun i a => f (w i a))

def deliveries (T : Test K A) (I : Sector) (κ : ℝ) (τ : Gal(K/ℚ)) (D : Band)
    (n : ℕ) (t : ℝ) : Submodule (𝓞 K) (X → 𝓞 K) where
  carrier := {x | deliversOn T I κ τ D n t x}
  add_mem' {x y} hx hy := by
    intro v u hu hu' L W w hw P b F h m hm hn g hg
    change W.Supplies _ _ (F.push W ((fun i a => x (w i a)) + (fun i a => y (w i a))))
    rw [map_add]
    exact (hx v u hu hu' L W w hw F h m hm hn g hg).add
      (hy v u hu hu' L W w hw F h m hm hn g hg)
  zero_mem' := by
    intro v u hu hu' L W w hw P b F h m hm hn g hg
    change W.Supplies _ _ (F.push W 0)
    rw [map_zero]
    exact World.has_zero
  smul_mem' d x hx := by
    intro v u hu hu' L W w hw P b F h m hm hn g hg
    exact Frame.supply_smul (F.stable_jet _ _ _ _) (hx v u hu hu' L W w hw F h m hm hn g hg) d

theorem supplied (h : x ∈ deliveries T c.J κ τ D n t)
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {F : Frame L.series P b} (hr : Ready F)
    {w : W.Val (fun _ => X)} (hw : W.Sees (T.read L) w) :
    Jet.projects F W c τ D n t (fun i a => x (w i a)) := by
  change deliversOn T c.J κ τ D n t x at h
  apply project_supplies
  have k := h v 1 one_pos le_rfl L W w (by simpa using hw) F hr
  rwa [one_mul] at k

theorem delivered : deliveries T c.J κ τ D n t ≤ streams T c κ τ D n t := by
  intro x hx
  change deliversOn T c.J κ τ D n t x at hx
  change ∀ᶠ v in cofinite, ListensAt _ _ _ _ _ _ _ _ v
  refine Eventually.of_forall fun v u hu hu' L W w hw P b F hr _ hn g hg => ?_
  exact project_supplies (hx v u hu hu' L W w hw F hr) 0 (Nat.zero_le _) hn g hg

theorem known_delivery (hx : Tapped T (.full I) κ t x) :
    x ∈ deliveries T I κ τ D n t := by
  intro v u hu hu' L W w hw P b F hr m hm hn g hg
  exact Frame.supply_exact (F.ceil_jet _ _ _ hg.1) (hx v u hu hu' L W w hw)

theorem zero_delivery (hx : Tapped T (.full I) κ 0 x) :
    x ∈ deliveries T I κ τ D 0 t := by
  intro v u hu hu' L W w hw P b F hr m hm hn g hg
  rw [F.jet_zero _ hm]
  have hy := hx v u hu hu' L W w hw
  rw [mul_zero] at hy
  exact Frame.supply_exact (BProbe.ceil_bot le_rfl) hy

theorem delivery_left :
    deliveries T I κ τ D n t ≤ deliveries (T+R) I κ τ D n t := by
  intro x hx v u hu hu' L W w hw P b F hr
  change deliversOn T I κ τ D n t x at hx
  rw [map_add,Test.read_add,World.sees_sup] at hw
  exact hx v u hu hu' L W w hw.1 F hr

theorem delivery_le {D' : Band} (hd : D' ≤ D) {t' : ℝ} (ht : t' ≤ t) :
    deliveries T I κ τ D n t ≤ deliveries T I κ τ D' n t' := by
  intro x hx v u hu hu' L W w hw P b F hr m hm hn g hg
  change deliversOn T I κ τ D n t x at hx
  exact hx v u hu hu' L W w hw F hr m hm hn g
    ⟨fun r h => (hg.1 r h).trans (mul_le_mul_of_nonneg_left ht hu.le),
      fun r h hm => hg.2 r h (fun h' => hm (hd h'))⟩

#print axioms delivered
#print axioms zero_delivery
end ErdosWoods.Comparison.Orders.Discount
