import OrdersOutputs
import OrdersMarksBill

/-!
# The simultaneous restoration inequality

All alphabets are compared on a common extension with both sets
of shadow registers present. The old list can vary with the packet.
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
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
variable {r : s.Leaf → 𝓞 K} {x y : Raw K b A q} {labels : s.Leaf → Finset Gal(K/ℚ)}
  {j : s.Leaf} {i : b}

variable {α μ : Type} [Fintype α] [Fintype μ]
  {R Y : α → Raw K b A q} {C E : α → Circuit K b A q} {e H M : ℝ}

variable {F : μ → Mark K α s}
  {ι : Type} [Fintype ι] {Z : ι → Output.Request K (α × b)}
  {U : Test K A}

/-- A single step in the marker construction. The multiplier at a
fixed leaf is shared by all packets. Only its product is required
to be compatible with the requested output taps. -/
structure Transition (v : FinPlace K) (κ t u : ℝ) (r : s.Leaf → 𝓞 K)
    (R Y : α → Raw K b A q) (C E : α → Circuit K b A q)
    (T : Test K A) where
  labels : α → s.Leaf → Finset Gal(K/ℚ)
  uniform : ∃ δ, Residue.Uniform v δ
  active (a : α) : Fresh v κ t (labels a) (Y a) T
  sep (a : α) : Separates v (labels a) r (R a) (Y a)
  nonzero (j : s.Leaf) : r j ≠ 0
  coord (a : α) : s.Leaf → b → b → 𝓞 K
  left (a : α) : (R a).Uses (coord a) (C a)
  right (a : α) : (Y a).Uses (coord a) (E a)
  table (a : α) : b → b → b → 𝓞 K
  old_table (a : α) : (C a).SameTable (table a)
  new_table (a : α) : (E a).SameTable (table a)
  old_bg (a : α) : ∃ H, t ≤ H ∧ (C a).background H ≤ T
  new_bg (a : α) : ∃ H, t ≤ H ∧ (E a).background H ≤ T
  bottom : 0 ≤ u
  scale : 3^s.height * u ≤ t

namespace Transition
variable [Profiles] [L.WindowLaws] (P : Transition v κ t u r R Y C E T)

def Digits (W : World L.series) (w : Signal W X) (t : ℝ) (r : s.Leaf → 𝓞 K)
    (R Y : α → Raw K b A q) := ∀ a j i, W.At (up t) (fun k p =>
      (Y a).val j i (w k p) - r j * (R a).val j i (w k p))

include P

omit [Fintype α] in
theorem receive (hw : W.Sees (T.read L) w) : Digits W w t r R Y := by
  obtain ⟨_,hd⟩ := P.uniform
  exact fun a => (P.active a).advance hd
    ((mul_nonneg (by positivity) P.bottom).trans P.scale) hw (P.sep a)

theorem relay
    (hp : ∀ i, Output.Permits (∏ j, r j) (Z i).m)
    (hl : ∀ i, (Z i).level ≤ u)
    (ht : Output.requests E Z ≤ T) :
    (Output.requests C Z).read L ≤ T.read L := by
  apply Output.all_requests hp hl ht
  intro W w hw a
  obtain ⟨_,ho,h₁⟩ := P.old_bg a
  obtain ⟨_,hn,h₂⟩ := P.new_bg a
  exact Circuit.recover (P.old_table a) (P.new_table a)
    (hw.mono (by obtain ⟨_,rfl⟩ := exists_add_of_le h₁; rw [Test.read_add]; exact le_sup_left))
    (hw.mono (by obtain ⟨_,rfl⟩ := exists_add_of_le h₂; rw [Test.read_add]; exact le_sup_left))
    ho hn P.bottom P.scale r ((P.left a).transfer (P.right a) (P.receive hw a))

/-- Recover the older markers, the output tests and any compatible
background plus fresh-digit taps. Only the first term incurs a loss. -/
theorem restore
    (he : 0 ≤ e) (hs : Shift v κ e r F) (hy : marks Y F t ≤ T)
    (hp : ∀ i, Output.Permits (∏ j, r j) (Z i).m)
    (hl : ∀ i, (Z i).level ≤ u) (ht : Output.requests E Z ≤ T)
    (hu : ∀ {W : World L.series} {w : Signal W X}, W.Sees (T.read L) w →
      Digits W w t r R Y → W.Sees (U.read L) w) :
    ((marks R F t + Output.requests C Z + U).read L).UB (T.read L)
      (Asymptotic.const L.U (budget q b F e)) := by
  rw [Test.read_add,Test.read_add]
  have hu' : U.read L ≤ T.read L :=
    Read.le_iff.mpr (fun _ _ hw => hu hw (P.receive hw))
  exact (((marks_ub (L:=L) (R:=R) he P.nonzero hs hy (fun hw => P.receive hw)).sup_right
    ((Output.requests C Z).read L)).sup_right (U.read L)).mono le_rfl
    (sup_le (sup_le le_rfl (P.relay hp hl ht)) hu')

#print axioms restore
end Transition
end ErdosWoods.Comparison.Orders.Tree
