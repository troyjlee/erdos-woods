import OrdersRecoverDigit
import OrdersRaw

/-!
# Logarithmic periods assembled from finite collections of windows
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

open Filter Profile ScaledModel Width
namespace Digits
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X} [L.WindowLaws]

open Residue
variable {δ : 𝓞 K} {F : Finset Band}

def bands (F : Finset Band) := {r : ℝ | ∃ D ∈ F, r ∈ D}

theorem assemble {x : Signal W (𝓞 K)} (h : F.Nonempty)
    (hw : ∀ D ∈ F, L.RealizesProfile W (.full I) (D.up 0 t) x) :
    IsBand (bands F) ∧ L.RealizesProfile W (.full I) (Profile.rise 0 t (bands F)) x := by
  induction F using Finset.induction_on with
  | empty => exact absurd h Finset.not_nonempty_empty
  | @insert D E _ ih =>
    have he : bands (insert D E) = (D:Set ℝ) ∪ bands E := by
      ext r
      simp [bands,or_and_right,exists_or]
    rw [he]
    rcases E.eq_empty_or_nonempty with rfl|hn
    · have hz : bands ∅ = ∅ := by ext; simp [bands]
      rw [hz,Set.union_empty]
      exact ⟨D.isBand,hw D (Finset.mem_insert_self ..)⟩
    obtain ⟨hs,ht⟩ := ih hn (fun B hB => hw B (Finset.mem_insert_of_mem hB))
    exact ⟨D.isBand.union hs,union D.isBand hs (hw D (Finset.mem_insert_self ..)) ht⟩

omit [L.WindowLaws] in
theorem from_marker [Profiles] {f : X → 𝓞 K} (hf : A.Typed I f)
    (hw : W.Sees (S.read L) w) (hm : Jet.leaf τ hf D t ≤ S) :
    L.RealizesProfile W (.full I) (D.up 0 t) (fun i a => τ⁻¹ • f (w i a)) := by
  obtain ⟨T,rfl⟩ := exists_add_of_le hm
  rw [Test.read_add,World.sees_sup,Jet.leaf,Test.read_win,
    Win.slope_one (w:=Win.marker _ _ _) rfl,Win.sees_read,Band.lid_zero] at hw
  exact hw.1.2

/-- A fresh packet may have overlapping, disconnected markers. Each
positive frequency only needs one representative modulo the period. -/
theorem readback [Profiles] {f : X → 𝓞 K} (hf : A.Typed I f)
    (h : Uniform v δ) (hc : Covers (Fintype.card (Res v)) (bands F))
    (ht : 0 ≤ t) (hl : ∀ D ∈ F, D.hi * t ≤ κ * (-Real.log (v.abv δ)))
    (hw : W.Sees (S.read L) w) (hm : ∀ D ∈ F, Jet.leaf τ hf D t ≤ S) :
    W.At (up t) (fun i a => Res.red v (τ⁻¹ • f (w i a))) := by
  obtain ⟨_,D,hD,_⟩ := hc 1 one_pos
  obtain ⟨hs,hx⟩ := assemble (F:=F) ⟨D,hD⟩ (fun D hD => from_marker hf hw (hm D hD))
  exact recover (f:=fun x => τ⁻¹ • f x) h hs hc (fun r ⟨B,hB,hr⟩ =>
    (mul_le_mul_of_nonneg_right hr.2.le ht).trans (hl B hB)) hx

#print axioms readback
end Digits
end ErdosWoods.Comparison.Orders.Tree
