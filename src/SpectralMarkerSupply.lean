import SpectralMarkerList

/-!
# Supply every order of every active elementary slot from the priced list
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration Cascade
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Tree.Shape} {κ e η δ Y t : ℝ}
namespace Active

open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice Filter
open scoped Topology
variable (U : L.Leaf → Board E F → ℕ)

variable {X b : Type} [Fintype b] {A : Env X}
    {I : Sector} {q : Direction η L I} (z : Raw E b A q)
    (hk : 0 < κ) (he : 0 ≤ e)

theorem pure (t : ℝ) : (z.solo (tag U hk he) t).Pure := by
  simp [Test.Pure,solo_eq,lines,Raw.line,Jet.leaf]
  intros; rfl

theorem line_le {x : Board E F} {l : L.Leaf} (h : U l x = 1) (t : ℝ) :
    z.line l x.1⁻¹ (Circuit.markerBand (x.2.val.scale κ hk) l he) t ≤
      z.solo (tag U hk he) t := by
  rw [Raw.solo,marks]
  exact single_le_sum
    (f:=fun i => z.line (tag U hk he i).leaf (tag U hk he i).label (tag U hk he i).band t)
    (fun _ _ => zero_le) (mem_univ (⟨l,⟨x,h⟩⟩ : Tags U))

def leaves (x : Board E F) := univ.filter fun l => U l x = 1

theorem card_leaves (hu : ∀ l x, U l x ≤ 1) (x : Board E F) :
    (leaves U x).card = ∑ l, U l x := by
  rw [leaves,card_filter]
  refine sum_congr rfl fun l _ => ?_
  rcases (by have := hu l x; omega : U l x = 0 ∨ U l x = 1) with h|h <;> simp [h]

variable [Finite X] [Nonempty X] {u : ℝ} {T : Test E A}
  {C : Circuit E b A q} {M : L.Leaf → b → b → 𝓞 E}

theorem delivers (hu : ∀ l x, U l x ≤ 1) (hz : z.Uses M C) (h : Pitch η)
    (hp : 2*L.height*η ≤ e) (hd : 0 ≤ u) (ht : 3^L.height * u ≤ t)
    (hb : C.background t ≤ T) (hm : z.solo (tag U hk he) t ≤ T)
    (x : Board E F) {n : ℕ} (hn : n ≤ ∑ l, U l x) (k : b) :
    C.out k ∈ deliveries T I κ x.1⁻¹ (x.2.val.scale κ hk) n u := by
  apply hz.orders (B:=leaves U x) h hk hd ht hb _ (hn.trans_eq (card_leaves U hu x).symm)
  intro l hl
  refine ⟨_,?_,(line_le U z hk he (mem_filter.mp hl).2 t).trans hm⟩
  exact h.path_sub _ _ he (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.depth_le l)) (by norm_num)) h.pos.le) hp)

#print axioms delivers
end Active

end ErdosWoods.Comparison.Orders.Radicals
