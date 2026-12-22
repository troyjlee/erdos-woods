import SelectedNullCatalogue
import SpectralEnvelope

/-!
# Realizing the two-phase lifting interface

A frequency and a conjugate side per slot suffice, even if several
slots use the same pair. The common baseline is a fixed integer profile
times the external scale m. For sufficiently large symmetric powers take
m=n*C with 2*Z ≤ m.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral Filtration
variable {s : Size} {A : Layout s} {X ι : Type} {K d Z : ℕ}
  {B : Book A.Label} {H ε : ℝ}

structure Sites (A : Layout s) (X : Type) where
  freq : X → ℝ
  side : X → Bool
  start : ∀ x, 1 ≤ freq x
  site : X → A.Label
  correct : ∀ x, freq x < A.domain.hi → (site x).1 = side x ∧ freq x ∈ (site x).2.val

namespace Sites

def core (U : Sites A X) : Set X := {x | U.freq x < A.domain.hi}

theorem pos (U : Sites A X) (x : X) : 0 ≤ U.freq x := zero_le_one.trans (U.start x)

def make (A : Layout s) (u : X → ℝ) (c : X → Bool) (h : ∀ x, 1 ≤ u x) : Sites A X := by
  have hi (x : X) : ∃ y : A.Label, y.1 = c x ∧ (u x < A.domain.hi → u x ∈ y.2.val) := by
    by_cases h' : u x < A.domain.hi
    · obtain ⟨I,hI,hx⟩ := A.cells.cover (u x) ⟨A.start.le.trans (h x),h'⟩
      exact ⟨⟨c x,⟨I,hI⟩⟩,rfl,fun _ => hx⟩
    obtain ⟨I,hI,_⟩ := A.cells.cover _ A.domain.lo_mem
    exact ⟨⟨c x,⟨I,hI⟩⟩,rfl,fun he => (h' he).elim⟩
  exact ⟨u,c,h,fun x => (hi x).choose,fun x hx =>
    ⟨(hi x).choose_spec.1,(hi x).choose_spec.2 hx⟩⟩

end Sites

namespace Fits

def extend (h : Fits A B H ε) (U : Sites A X) (m : ℕ)
    (hk : 0 < K) (hz : 2*Z ≤ K*d) : Filtration.Extension X A.Label ι K d Z where
  core := U.core
  site := U.site
  base x := m * B.principal (U.freq x)
  W x := B.apply (fun _ => 2*Z) (U.side x) (U.freq x)
  D f x i := B.apply (fun y => f y i) (U.side x) (U.freq x)
  positive := hk
  space := hz
  core_eq f x hx i := by
    obtain ⟨he,hu⟩ := U.correct x hx
    rw [← he]
    exact h.on_core (fun y => f y i) (U.site x) hu
  zero := by
    funext x i
    exact B.zero _ _
  mono _ _ h' x i := B.mono (fun y => h' y i) _ _
  envelope _ hf _ _ i := B.mono (fun y => hf y i) _ _

variable (h : Fits A B H ε) (U : Sites A X) (m : ℕ)
    (hk : 0 < K) (hz : 2*Z ≤ K*d)

theorem baseline_le (x : X) :
    (h.extend (ι:=ι) U m hk hz).base x ≤ m*Fintype.card B.Label :=
  Nat.mul_le_mul_left _ (B.principal_le (U.pos x))

theorem W_le (x : X) :
    (h.extend (ι:=ι) U m hk hz).W x ≤ 2*Z*Fintype.card B.Label :=
  B.apply_le (fun _ => le_rfl) _ (U.pos x)

theorem W_gap {x : X} (hx : x ∉ U.core) (hu : U.freq x ≤ H) :
    (h.extend (ι:=ι) U m hk hz).W x = 0 :=
  h.gap _ _ (not_lt.mp hx) hu

theorem W_tail {J : Type} [Fintype J] (v : J → X) (w : J → ℝ)
    (ht : Test (fun j => U.freq (v j)) w) :
    (∑ j, if v j ∈ U.core then (0:ℝ) else w j*(h.extend (ι:=ι) U m hk hz).W (v j)) ≤ 2*Z*ε := by
  have he := (h.bound (2*Z)).sum (fun j => U.freq (v j)) w (fun j => U.side (v j)) ht
  push_cast at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun j _ => ?_
  dsimp only [exterior,extend]
  by_cases hj : U.freq (v j) < A.domain.hi
  · simp [Sites.core,hj,hj.not_ge]
  simp [Sites.core,hj,not_lt.mp hj]

theorem expand {q : A.Label → ι → ℕ} (i : ι) (x : X) (hq : ∀ y, q y i ≤ m) :
    (h.extend (ι:=ι) U m hk hz).base x + (h.extend U m hk hz).D q x i =
      ∑ l : B.Label, B.copies m (fun y => q y i) l * (B.tile l).bitAt (U.side x) (U.freq x) :=
  (B.expand (q:=fun y => q y i) hq _ (U.pos x)).symm

theorem offered {a : X → ℕ} (ha : (h.extend (ι:=ι) U m hk hz).Offered a) (hm : 2*Z ≤ m) :
    ∃ (n : B.Label → ℕ) (S : X → Prop), (∀ l, n l ≤ m) ∧
      ∀ x, a x = (∑ l, n l * (B.tile l).bitAt (U.side x) (U.freq x)) +
        if x ∈ U.core ∧ S x then Z else 0 := by
  obtain ⟨q,i,S,hq,he⟩ := ha
  have hq' := fun y => (hq y i).trans hm
  exact ⟨_,S,B.copies_le (q:=fun y => q y i) hq',fun x => by
    rw [he,h.expand U m hk hz (q:=q) i x hq'];rfl⟩

theorem residual {a : X → ℕ} (ha : (h.extend (ι:=ι) U m hk hz).Residual a) (hm : 2*Z ≤ m) :
    ∃ (n : B.Label → ℕ) (e : X → ℕ), (∀ l, n l ≤ m) ∧
      (∀ x, e x ≤ d) ∧ (∀ x ∉ U.core, e x = 0) ∧
      ∀ x, a x = (∑ l, n l * (B.tile l).bitAt (U.side x) (U.freq x)) + e x := by
  obtain ⟨q,i,e,hq,hb,h0,he⟩ := ha
  have hq' := fun y => (hq y i).trans hm
  exact ⟨_,e,B.copies_le (q:=fun y => q y i) hq',hb,h0,fun x => by
    rw [he,h.expand U m hk hz (q:=q) i x hq']⟩

end Fits

end ErdosWoods.Comparison.Orders.Null
