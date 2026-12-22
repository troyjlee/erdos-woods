import SpectralStairs

/-!
# Exact description of the orders along a two-phase sink

On the core, the selected order is clipped at successive intermediate
targets. Off the core it stays at the final extension. A common
baseline can be added everywhere, independently of the selected
orders and the extension.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] [Fintype ι] {K d : ℕ}

structure Trail (X ι : Type) (K d : ℕ) where
  core : Set X
  base : X → ℕ
  high : X → ι → ℕ
  low : X → ι → ℕ
  target : X → ι → ℕ
  ask : X → ι → ℕ
  ext : ℕ → X → ι → ℕ
  positive : 0 < K
  ordered : ∀ x ∈ core, ∀ i, target x i ≤ low x i ∧ low x i ≤ ask x i ∧
    ask x i ≤ high x i ∧ high x i ≤ K*d
  agrees : ∀ j x, x ∈ core → ∀ i, ext j x i = path (high x i) (low x i) (target x i) K d j
  dominates : ∀ j x, x ∉ core → ∀ i, ext (2*K) x i ≤ ext j x i

namespace Trail
variable (T : Trail X ι K d) {x : X}

def input (x : X) (i : ι) :=
  T.base x + if x ∈ T.core then T.ask x i else T.ext (2*K) x i

def model (j : ℕ) (x : X) (i : ι) := T.base x + T.ext j x i
def packet (j : ℕ) := T.model (j+1)
def held := follow T.input T.packet
def residue := leave T.input T.packet

omit [Fintype ι] in
theorem outside (hx : x ∉ T.core) (i : ι) (j : ℕ) :
    T.held j x i = T.model (2*K) x i := by
  induction j with
  | zero => simp [held,follow,input,model,hx]
  | succ j ih =>
    change min (T.held j x i) (T.packet j x i) = _
    rw [ih,min_eq_left]
    exact Nat.add_le_add_left (T.dominates _ x hx i) _

omit [Fintype ι] in
theorem inside (hx : x ∈ T.core) (i : ι) (j : ℕ) :
    T.held j x i = T.base x + min (T.ask x i) (T.ext j x i) := by
  obtain ⟨hb,hl,ha,hh⟩ := T.ordered x hx i
  induction j with
  | zero =>
    simp [held,follow,input,T.agrees _ _ hx,path_start (hl.trans ha),hx,ha]
  | succ j ih =>
    have hm : T.ext (j+1) x i ≤ T.ext j x i := by
      rw [T.agrees _ _ hx,T.agrees _ _ hx]
      exact (change hb hh).1
    change min (T.held j x i) (T.packet j x i) = _
    rw [ih,packet,model]
    omega

omit [Fintype ι] in
theorem terminal : T.held (2*K) = T.model (2*K) := by
  funext x i
  by_cases hx : x ∈ T.core
  · obtain ⟨hb,hl,ha,hh⟩ := T.ordered x hx i
    rw [T.inside hx i,model,T.agrees _ _ hx,finish T.positive (hl.trans ha) hh,
      min_eq_right (hb.trans hl)]
  · exact T.outside hx i _

#print axioms terminal
end Trail
end ErdosWoods.Comparison.Orders.Filtration
