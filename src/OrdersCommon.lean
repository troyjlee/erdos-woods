import OrdersTuple

/-!
# Lower bound for a common probe on the graph of a packet map

Let z be the differences, y the block coordinates and x = z + F y.
Suppose the supplied marker on x covers M, and the ordinary taps on z
also cover M. Then one can recover a common subprobe of capacity at
least cap M minus the conditional cost of the same marker on F y.
In particular its digit support is no larger than that of M on x.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Transport
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {A B R : BProbe L I X} {f : ∀ i, Y i →+ X i}

def left (X Y : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] (i : ι) :
    X i × Y i →+ X i := AddMonoidHom.fst _ _

def right (X Y : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] (i : ι) :
    X i × Y i →+ Y i := AddMonoidHom.snd _ _

def graph (f : ∀ i, Y i →+ X i) : ∀ i, X i × Y i →+ X i :=
  left X Y + fun i => (f i).comp (right X Y i)

def linked (U : BProbe L I X) (G : BProbe L I Y) :=
  U.pull (left X Y) ⊔ G.pull (right X Y)

def common (A : BProbe L I X) (G : BProbe L I Y) (f : ∀ i, Y i →+ X i) :=
  A.pull (graph f) ⊓ linked A G

theorem graph_cap (A : BProbe L I X) (f : ∀ i, Y i →+ X i) :
    (A.pull (graph f)).cap = A.cap := by
  apply cap_pull
  exact Eventually.of_forall fun i x => ⟨(x,0),show x + f i 0 = x by simp⟩

theorem incremental (A : BProbe L I X) (G : BProbe L I Y) (f : ∀ i, Y i →+ X i) :
    (A.pull (graph f)).defect (linked A G) ≤ (A.pull f).defect G := by
  have h : A.pull (graph f) ≤ (A.pull f).pull (right X Y) ⊔ A.pull (left X Y) := by
    rw [sup_comm,pull_pull]
    exact pull_add_le _ _ _
  rw [linked,sup_comm]
  exact (defect_mono h le_rfl).trans ((defect_sup_right _ _ _).trans (defect_pull_le _ _ _))

theorem common_cap (A : BProbe L I X) (G : BProbe L I Y) (f : ∀ i, Y i →+ X i) :
    A.cap - (A.pull f).defect G ≤ (common A G f).cap := by
  have he := incremental A G f
  rw [defect_inf, graph_cap] at he
  unfold common
  linarith only [he]

theorem common_le_graph (G : BProbe L I Y) (f : ∀ i, Y i →+ X i) (h : A ≤ B) :
    common A G f ≤ B.pull (graph f) := inf_le_left.trans (pull_mono _ h)

theorem common_le_links (G : BProbe L I Y) (f : ∀ i, Y i →+ X i) (h : A ≤ B) :
    common A G f ≤ linked B G :=
  inf_le_right.trans (sup_le_sup (pull_mono _ h) le_rfl)

/-- Any simultaneous endomorphism killed by the marker is invisible to
the common reading, provided the packet map intertwines it. -/
theorem common_kill (G : BProbe L I Y) (f : ∀ i, Y i →+ X i)
    (u : ∀ i, X i × Y i →+ X i × Y i) (v : ∀ i, X i →+ X i) (h : A.pull v = ⊥)
    (he : ∀ i x, graph f i (u i x) = v i (graph f i x)) :
    (common A G f).pull u = ⊥ := by
  apply le_bot_iff.mp
  refine le_trans (pull_mono u (common_le_graph G f (le_refl A))) ?_
  rw [pull_pull]
  refine Eq.le (Eq.trans (pull_congr A (g := fun i => (v i).comp (graph f i)) (Eventually.of_forall he)) ?_)
  rw [← pull_pull,h,pull_bot]

#print axioms common_cap
end ErdosWoods.Comparison.Orders.Transport
