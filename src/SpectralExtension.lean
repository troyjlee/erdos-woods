import SpectralSinkBound

/-!
# Lifting a side profile to a two-phase sink

The permitted profiles are indexed by the side and the interval,
while the selected high or low label may depend on the full slot.
The lift needs only agreement on the core, monotonicity and an exterior
envelope for bounded profiles. The final order need not vanish.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

structure Extension (X Y ι : Type) (K d Z : ℕ) where
  core : Set X
  site : X → Y
  base : X → ℕ
  W : X → ℕ
  D : (Y → ι → ℕ) → X → ι → ℕ
  positive : 0 < K
  space : 2*Z ≤ K*d
  core_eq : ∀ f, ∀ x ∈ core, ∀ i, D f x i = f (site x) i
  zero : D 0 = 0
  mono : Monotone D
  envelope : ∀ f, (∀ y i, f y i ≤ 2*Z) → ∀ x ∉ core, ∀ i, D f x i ≤ W x

namespace Extension
variable (P : Extension X Y ι K d Z)

structure Demand (P : Extension X Y ι K d Z) where
  H : Y → ι → ℕ
  L : Y → ι → ℕ
  B : Y → ι → ℕ
  takeHigh : X → ι → Prop
  below : B ≤ L
  between : L ≤ H
  cap : ∀ y i, H y i ≤ 2*Z

namespace Demand
variable {P} (U : P.Demand)

def pathAt (j : ℕ) (y : Y) (i : ι) := path (U.H y i) (U.L y i) (U.B y i) K d j

theorem path_limits (j : ℕ) (y : Y) (i : ι) :
    U.B y i ≤ U.pathAt j y i ∧ U.pathAt j y i ≤ 2*Z := by
  have h := limits (K:=K) (d:=d) (j:=j) (U.between y i) (U.below y i)
  exact ⟨h.1,h.2.trans (U.cap y i)⟩

theorem path_end : U.pathAt (2*K) = U.B := by
  funext y i
  exact finish P.positive (U.between y i) ((U.cap y i).trans P.space)

def pick (x : X) (i : ι) :=
  if U.takeHigh x i then U.H (P.site x) i else U.L (P.site x) i

def trail : Trail X ι K d where
  core := P.core
  base := P.base
  high x := U.H (P.site x)
  low x := U.L (P.site x)
  target x := U.B (P.site x)
  ask := U.pick
  ext j := P.D (U.pathAt j)
  positive := P.positive
  ordered x _ i := by
    have h := U.between (P.site x) i
    refine ⟨U.below _ _, ?_, ?_, (U.cap _ _).trans P.space⟩ <;>
      unfold pick <;> split <;> first | exact le_rfl | exact h
  agrees j x hx i := P.core_eq _ x hx i
  dominates j x _ i := by
    rw [path_end]
    exact P.mono (fun y k => (U.path_limits j y k).1) x i

theorem exterior (x : X) (hx : x ∉ P.core) (j : ℕ) (i : ι) : U.trail.ext j x i ≤ P.W x :=
  P.envelope (U.pathAt j) (fun y k => (U.path_limits j y k).2) x hx i

theorem initial (x : X) (i : ι) :
    U.trail.input x i = P.base x + if x ∈ P.core then U.pick x i else P.D U.B x i := by
  simp [Trail.input,trail,U.path_end]

theorem terminal (x : X) (i : ι) :
    U.trail.held (2*K) x i = P.base x + P.D U.B x i := by
  rw [U.trail.terminal]
  simp [Trail.model,trail,U.path_end]

#print axioms terminal
end Demand
end Extension
end ErdosWoods.Comparison.Orders.Filtration
